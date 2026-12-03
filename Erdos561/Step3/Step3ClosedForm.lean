module

public import Erdos561.Engine.IteratedLovasz

@[expose] public section

/-!
# Step 3 Closed-Form Closure & Complete Erdős #561 Lower Bound (`dkFam_edge_lower_bound`)

This file proves the universal Step-3 theorem for `F = dkFam n m d k` when
`D := ellFam F 2 - 1 ≥ 3`, `Δ(G) ≤ D`, and `matchingNum G ≤ lenFam F - 1`,
and combines it with `SimFamily.lean` (base cases + Step 1 + Step 2) to establish
the full simultaneous-arrowing lower bound `dkFam_edge_lower_bound`.

## Structure
- **Section 1**: Foundational upgrades & analytic helpers:
  - `exact_hitting_deg_D_uncond`: unconditional `a.length + countGe b D - 1 ≤ X.card + γ_tot` (1-drop domination, NO `γ_tot < a.length` needed!)
  - `cubic_bridge_domination_full`: `domNumOn G K ≤ w - 1` for every `D = 3, b = 1` component with `w ≥ 3`
  - `dom_lower_bound_deg`: `K.card ≤ (D + 1) * domNumOn G K`
  - `dkFam_layerW_shift`, `dkFam_even_D_k_zero`, `dkFam_odd_D_ge5_branch1`
  - Analytic lower bounds on `exactRemSeq` and `layerW`
- **Section 2**: Universal Step-3 closure for Branch II (Shift + Non-Shift Boxes 0–3) and Pure Branch I
- **Section 3**: Strong induction `dkFam_edge_lower_bound`
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos561

section Step3Foundations

/-! ### 1A. Unconditional Exact Vertex-Disjoint `K_{1, D}` Hitting Lemma (1-Drop Domination) -/

/-- **Unconditional Exact `K_{1, D}` Hitting Lemma** (NO `γ_tot < a.length` hypothesis needed!):
If `G → (a, b)` with `countGe b D ≥ 1`, `Ks` are `LovaszComp G D 1 (D - 1)`, and
`Hp := deleteVertsEdges (delIntEdgesList G Ks) X` has `Δ(Hp) ≤ D - 1`, then
`a.length + countGe b D - 1 ≤ X.card + (Ks.map (domNumOn G)).sum`!

Proof (4-line 1-drop domination):
Pick `Q_R ⊆ Q_tot` of size `min Q_tot.card (a.length - 1)`, let `Q_B := Q_tot \ Q_R`,
pick `X_B ⊆ X` of size `min X.card (countGe b D - 1 - Q_B.card)`, and `X_R := X \ X_B`.
Color `R := R_dom(Q_R) ⊔ Inc_G(X_R)`.
- Red has vertex cover `Q_R ∪ X_R` of size `≤ a.length - 1` (no `starForestL a`).
- Blue `G \ R` minus `U_B := X_B ∪ Q_B` (size `≤ countGe b D - 1`) has `Δ ≤ D - 1`, because
  every `v ∈ K \ U_B` has either a Red edge incident to `Q_R` or an edge to its dominator in `Q_B ⊆ U_B`! -/
theorem exact_hitting_deg_D_uncond {N : ℕ} {G : SimpleGraph (Fin N)} {D : ℕ} (hD : 3 ≤ D)
    {a b : List ℕ} (ha : IsValidSeq a)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hBq : 1 ≤ countGe b D)
    (Ks : List (Finset (Fin N)))
    (hcomp : ∀ K ∈ Ks, LovaszComp G D 1 (D - 1) K)
    (X : Finset (Fin N)) (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1) :
    a.length + countGe b D - 1 ≤ X.card + (Ks.map (domNumOn G)).sum := by
  by_contra hlt; push Not at hlt
  have ha1 : 1 ≤ a.length := isValidSeq_length_pos ha
  have hexQ : ∀ K : {K // K ∈ Ks}, ∃ Q : Finset (Fin N), IsDomSet G K.1 Q ∧ Q.card = domNumOn G K.1 := fun K =>
    exists_min_domSet G K.1
  choose fQ hfQ_dom hfQ_card using hexQ
  let Q_tot : Finset (Fin N) := Ks.toFinset.attach.biUnion (fun K => fQ ⟨K.1, List.mem_toFinset.mp K.2⟩)
  have hQ_card : Q_tot.card ≤ (Ks.map (domNumOn G)).sum := by
    have haux : ∀ (L : List (Finset (Fin N))) (hL : ∀ K ∈ L, K ∈ Ks),
        (L.toFinset.attach.biUnion (fun K => fQ ⟨K.1, hL K.1 (List.mem_toFinset.mp K.2)⟩)).card ≤
          (L.map (domNumOn G)).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons K L' ihL =>
        intro hL
        have hsub : ((K :: L').toFinset.attach.biUnion (fun C => fQ ⟨C.1, hL C.1 (List.mem_toFinset.mp C.2)⟩)) ⊆
            fQ ⟨K, hL K (List.mem_cons_self ..)⟩ ∪
              (L'.toFinset.attach.biUnion (fun C => fQ ⟨C.1, hL C.1 (List.mem_cons_of_mem _ (List.mem_toFinset.mp C.2))⟩)) := by
          intro v hv
          rcases Finset.mem_biUnion.mp hv with ⟨⟨C, hC⟩, _, hvQ⟩
          rw [List.mem_toFinset] at hC
          rcases List.mem_cons.mp hC with rfl | hCL'
          · exact Finset.mem_union_left _ hvQ
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨C, List.mem_toFinset.mpr hCL'⟩, Finset.mem_attach _ _, hvQ⟩)
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        rw [hfQ_card ⟨K, hL K (List.mem_cons_self ..)⟩] at hle
        dsimp only at hle
        rw [List.map_cons, List.sum_cons]
        have hih := ihL (fun C hC => hL C (List.mem_cons_of_mem _ hC))
        omega
    exact haux Ks (fun _ h => h)
  -- For every `K ∈ Ks` and `v ∈ K`, there exists `u ∈ K` with `G.Adj v u ∧ (v ∈ Q_tot ∨ u ∈ Q_tot)`
  -- (and if `v ∉ Q_tot`, specifically `u ∈ Q_tot`!)
  have hdom_edge : ∀ K ∈ Ks, ∀ v ∈ K, ∃ u ∈ K, G.Adj v u ∧ (v ∈ Q_tot ∨ u ∈ Q_tot) := by
    intro K hK v hv
    have hQsub : fQ ⟨K, hK⟩ ⊆ Q_tot := fun x hx =>
      Finset.mem_biUnion.mpr ⟨⟨K, List.mem_toFinset.mpr hK⟩, Finset.mem_attach _ _, hx⟩
    by_cases hvQ : v ∈ fQ ⟨K, hK⟩
    · have hdef : D - degIn G K v ≤ bdryDef G D K :=
        Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hv
      have hpos : 0 < degIn G K v := by have := (hcomp K hK).hb_le; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2, Or.inl (hQsub hvQ)⟩
    · rcases (hfQ_dom ⟨K, hK⟩).2 v hv with h1 | ⟨u, huQ, hadj⟩
      · exact absurd h1 hvQ
      · exact ⟨u, (hfQ_dom ⟨K, hK⟩).1 huQ, hadj.symm, Or.inr (hQsub huQ)⟩
  -- Split `Q_tot = Q_R ⊔ Q_B` with `Q_R.card = min Q_tot.card (a.length - 1)`!
  obtain ⟨Q_R, hQR_sub, hQR_card⟩ :=
    Finset.exists_subset_card_eq (show min Q_tot.card (a.length - 1) ≤ Q_tot.card from min_le_left _ _)
  let Q_B := Q_tot \ Q_R
  have hQB_card : Q_B.card = Q_tot.card - Q_R.card := Finset.card_sdiff_of_subset hQR_sub
  -- Split `X = X_R ⊔ X_B` with `X_B.card = min X.card (countGe b D - 1 - Q_B.card)`!
  obtain ⟨X_B, hXB_sub, hXB_card⟩ :=
    Finset.exists_subset_card_eq (show min X.card (countGe b D - 1 - Q_B.card) ≤ X.card from min_le_left _ _)
  let X_R := X \ X_B
  have hXR_card : X_R.card = X.card - X_B.card := Finset.card_sdiff_of_subset hXB_sub
  have hRed_cap : Q_R.card + X_R.card ≤ a.length - 1 := by omega
  have hBlue_cap : X_B.card + Q_B.card ≤ countGe b D - 1 := by omega
  set G_rem := delIntEdgesList G Ks
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => (G.Adj x y ∧ ¬ G_rem.Adj x y ∧ (x ∈ Q_R ∨ y ∈ Q_R)) ∨
        (G.Adj x y ∧ (x ∈ X_R ∨ y ∈ X_R))
      symm := ⟨fun _ _ h => h.elim (fun ⟨h1, h2, h3⟩ => Or.inl ⟨h1.symm, fun hn => h2 hn.symm, h3.symm⟩)
        (fun ⟨h1, h2⟩ => Or.inr ⟨h1.symm, h2.symm⟩)⟩
      loopless := ⟨fun x h => h.elim (fun ⟨h1, _⟩ => G.loopless.irrefl x h1) (fun ⟨h1, _⟩ => G.loopless.irrefl x h1)⟩ }
  have hRle : R ≤ G := fun _ _ h => h.elim (fun h1 => h1.1) (fun h1 => h1.1)
  rcases hArr R hRle with hred | hblue
  · -- Red has vertex cover `Q_R ∪ X_R` of size `≤ a.length - 1`: contradiction!
    have hle := ge_stars_le_cover_card ⊥ R (Q_R ∪ X_R) a 1 (fun v => by simp) le_rfl
      (fun x y h => by
        rcases h with ⟨_, _, hQ⟩ | ⟨_, hX⟩
        · exact hQ.elim (fun hx => Or.inr (Or.inl (Finset.mem_union_left _ hx)))
            (fun hy => Or.inr (Or.inr (Finset.mem_union_left _ hy)))
        · exact hX.elim (fun hx => Or.inr (Or.inl (Finset.mem_union_right _ hx)))
            (fun hy => Or.inr (Or.inr (Finset.mem_union_right _ hy)))) hred
    have hA1 : countGe a 1 = a.length := by
      rw [countGe_eq_card_fin]
      have : Finset.univ.filter (fun i : Fin a.length => 1 ≤ a[i]) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos ha i
      rw [this, Finset.card_univ, Fintype.card_fin]
    have hUcard : (Q_R ∪ X_R).card ≤ Q_R.card + X_R.card := Finset.card_union_le _ _
    omega
  · -- Blue `G \ R` minus `U_B := X_B ∪ Q_B` (`|U_B| ≤ countGe b D - 1`) has `Δ ≤ D - 1`!
    set U_B := X_B ∪ Q_B
    set B₀ := deleteVertsEdges (G \ R) U_B
    have hB₀_deg : ∀ v : Fin N, B₀.degree v ≤ D - 1 := by
      intro v
      by_cases hvU : v ∈ U_B
      · have h0 : B₀.neighborFinset v = ∅ := by
          ext w; simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
          intro hw; exact hw.2.1 hvU
        rw [← B₀.card_neighborFinset_eq_degree, h0]; simp
      · by_cases hvK : ∃ K ∈ Ks, v ∈ K
        · obtain ⟨K, hK, hvK⟩ := hvK
          obtain ⟨u, huK, hadj, hQ⟩ := hdom_edge K hK v hvK
          have hnot_rem : ¬ G_rem.Adj v u := by
            have haux : ∀ L : List (Finset (Fin N)), K ∈ L → ∀ (H : SimpleGraph (Fin N)), ¬ (delIntEdgesList H L).Adj v u := by
              intro L hKL; induction L with
              | nil => simp at hKL
              | cons K' L' ihL =>
                intro H; rcases List.mem_cons.mp hKL with rfl | hmem
                · intro h1; exact ((delIntEdges_adj H K v u).mp (delIntEdgesList_le (delIntEdges H K) L' h1)).2 ⟨hvK, huK⟩
                · exact ihL hmem (delIntEdges H K')
            exact haux Ks hK G
          -- Show `u ∈ G.neighborFinset v \ B₀.neighborFinset v`!
          have hu_in_G : u ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).mpr hadj
          have hu_not_B₀ : u ∉ B₀.neighborFinset v := by
            intro hmem
            have hB := (mem_neighborFinset _ _ _).mp hmem
            have hv_notQB : v ∉ Q_B := fun h => hvU (Finset.mem_union_right _ h)
            have hu_notQB : u ∉ Q_B := fun h => hB.2.2 (Finset.mem_union_right _ h)
            rcases hQ with hvQ | huQ
            · have hvQR : v ∈ Q_R := by
                by_contra hnot; exact hv_notQB (Finset.mem_sdiff.mpr ⟨hvQ, hnot⟩)
              exact hB.1.2 (Or.inl ⟨hadj, hnot_rem, Or.inl hvQR⟩)
            · have huQR : u ∈ Q_R := by
                by_contra hnot; exact hu_notQB (Finset.mem_sdiff.mpr ⟨huQ, hnot⟩)
              exact hB.1.2 (Or.inl ⟨hadj, hnot_rem, Or.inr huQR⟩)
          have hsub : B₀.neighborFinset v ⊆ (G.neighborFinset v).erase u := fun w hw => by
            refine Finset.mem_erase.mpr ⟨fun hwu => hu_not_B₀ (hwu ▸ hw), ?_⟩
            exact (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hw).1.1
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hu_in_G, B₀.card_neighborFinset_eq_degree,
              G.card_neighborFinset_eq_degree, (hcomp K hK).hdeg_G v hvK] at hle
          exact hle
        · push Not at hvK
          have hsub_H : B₀.neighborFinset v ⊆ (deleteVertsEdges G_rem X).neighborFinset v := fun w hw => by
            rw [mem_neighborFinset] at hw ⊢
            have hGvw : G.Adj v w := hw.1.1
            have hv_notXR : v ∉ X_R := fun hx => hw.1.2 (Or.inr ⟨hGvw, Or.inl hx⟩)
            have hw_notXR : w ∉ X_R := fun hx => hw.1.2 (Or.inr ⟨hGvw, Or.inr hx⟩)
            have hv_notX : v ∉ X := fun hx => hv_notXR (Finset.mem_sdiff.mpr ⟨hx, fun h => hw.2.1 (Finset.mem_union_left _ h)⟩)
            have hw_notX : w ∉ X := fun hx => hw_notXR (Finset.mem_sdiff.mpr ⟨hx, fun h => hw.2.2 (Finset.mem_union_left _ h)⟩)
            have hrem : G_rem.Adj v w := by
              have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, v ∉ K) →
                  ∀ (H : SimpleGraph (Fin N)), H.Adj v w → (delIntEdgesList H L).Adj v w := by
                intro L; induction L with
                | nil => intro _ H hH; exact hH
                | cons K L' ihL =>
                  intro hnot H hH
                  refine ihL (fun K' hK' => hnot K' (List.mem_cons_of_mem _ hK')) (delIntEdges H K) ?_
                  rw [delIntEdges_adj]; exact ⟨hH, fun ⟨hv1, _⟩ => hnot K (List.mem_cons_self ..) hv1⟩
              exact haux Ks hvK G hGvw
            exact ⟨hrem, hv_notX, hw_notX⟩
          have hle := Finset.card_le_card hsub_H
          rw [B₀.card_neighborFinset_eq_degree, (deleteVertsEdges G_rem X).card_neighborFinset_eq_degree] at hle
          exact le_trans hle (hHdeg v)
    have hle := ge_stars_le_cover_card B₀ (G \ R) U_B b D hB₀_deg (by omega)
      (fun x y h => by
        by_cases hx : x ∈ U_B
        · exact Or.inr (Or.inl hx)
        · by_cases hy : y ∈ U_B
          · exact Or.inr (Or.inr hy)
          · exact Or.inl ⟨h, hx, hy⟩) hblue
    have hUcard : U_B.card ≤ X_B.card + Q_B.card := Finset.card_union_le _ _
    omega

/-! ### 1B. `cubic_bridge_domination_full` (`D = 3, b = 1, w ≥ 3 → γ(K) ≤ w - 1`) & `dom_lower_bound_deg` -/

/-- Trivial degree lower bound on domination number: `K.card ≤ (D + 1) * domNumOn G K`. -/
lemma dom_lower_bound_deg {N D : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (hdeg : ∀ v ∈ K, degIn G K v ≤ D) :
    K.card ≤ (D + 1) * domNumOn G K := by
  obtain ⟨Q, hQ_dom, hQ_card⟩ := exists_min_domSet G K
  have hcov : K ⊆ Q.biUnion (fun q => insert q (nbrIn G K q)) := fun v hv => by
    rcases hQ_dom.2 v hv with hvQ | ⟨q, hqQ, hadj⟩
    · exact Finset.mem_biUnion.mpr ⟨v, hvQ, Finset.mem_insert_self _ _⟩
    · exact Finset.mem_biUnion.mpr ⟨q, hqQ, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv, hadj⟩)⟩
  calc K.card ≤ (Q.biUnion (fun q => insert q (nbrIn G K q))).card := Finset.card_le_card hcov
    _ ≤ ∑ q ∈ Q, (insert q (nbrIn G K q)).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, (D + 1) := Finset.sum_le_sum (fun q hq => by
        rw [Finset.card_insert_of_notMem (notMem_nbrIn_self G K q)]
        have := hdeg q (hQ_dom.1 hq); change degIn G K q + 1 ≤ D + 1; omega)
    _ = Q.card * (D + 1) := by simp
    _ = (D + 1) * domNumOn G K := by rw [hQ_card, mul_comm]

/-- Helper: Even-order `2 * w'` graph (`w' ≥ 2`) with `degIn ≤ 3` and total deficit `∑ (3 - degIn) ≤ 2`
has `domNumOn G K' ≤ w' - 1` (generalizes the body of `cubic_bridge_domination` to `≤ 2`). -/
lemma even_cubic_def_le_two_domination {N w' : ℕ} (G : SimpleGraph (Fin N)) (K' : Finset (Fin N))
    (hcard : K'.card = 2 * w') (hw' : 2 ≤ w')
    (hdeg_le : ∀ v ∈ K', degIn G K' v ≤ 3)
    (hdef_le : ∑ v ∈ K', (3 - degIn G K' v) ≤ 2) :
    domNumOn G K' ≤ w' - 1 := by
  have hdeg_pos : ∀ v ∈ K', 1 ≤ degIn G K' v := fun v hv => by
    have h1 : 3 - degIn G K' v ≤ ∑ u ∈ K', (3 - degIn G K' u) :=
      Finset.single_le_sum (f := fun u => 3 - degIn G K' u) (fun _ _ => Nat.zero_le _) hv
    have := hdeg_le v hv; omega
  have hex_v0 : ∃ v₀ ∈ K', degIn G K' v₀ = 3 := by
    by_contra hall; push Not at hall
    have hge1 : ∀ v ∈ K', 1 ≤ 3 - degIn G K' v := fun v hv => by
      have := hdeg_le v hv; have := hall v hv; omega
    have hsum : K'.card ≤ ∑ v ∈ K', (3 - degIn G K' v) := by
      calc K'.card = ∑ _v ∈ K', 1 := by simp
        _ ≤ _ := Finset.sum_le_sum hge1
    omega
  obtain ⟨v₀, hv₀K', hv₀deg⟩ := hex_v0
  let N₀ := nbrIn G K' v₀
  let N₀cl := insert v₀ N₀
  have hN₀_card : N₀.card = 3 := hv₀deg
  have hN₀_sub : N₀ ⊆ K' := nbrIn_subset G K' v₀
  have hN₀cl_sub : N₀cl ⊆ K' := Finset.insert_subset hv₀K' hN₀_sub
  have hN₀cl_card : N₀cl.card = 4 := by
    rw [Finset.card_insert_of_notMem (notMem_nbrIn_self G K' v₀), hN₀_card]
  let R := K' \ N₀cl
  have hR_card : R.card = 2 * w' - 4 := by rw [Finset.card_sdiff_of_subset hN₀cl_sub, hcard, hN₀cl_card]
  let Iso := R.filter (fun u => degIn G R u = 0)
  let R' := R \ Iso
  have hIso_sub : Iso ⊆ R := Finset.filter_subset _ _
  have hIso_le_R : Iso.card ≤ R.card := Finset.card_le_card hIso_sub
  have hR'_card : R'.card = R.card - Iso.card := Finset.card_sdiff_of_subset hIso_sub
  have hR'_noIso : ∀ u ∈ R', ∃ z ∈ R', G.Adj u z := fun u hu => by
    have huR := (Finset.mem_sdiff.mp hu).1
    have huNotI := (Finset.mem_sdiff.mp hu).2
    have hpos : 0 < degIn G R u := by
      by_contra h0; push Not at h0
      exact huNotI (Finset.mem_filter.mpr ⟨huR, by omega⟩)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    rcases Finset.mem_filter.mp hz with ⟨hzR, huz⟩
    refine ⟨z, Finset.mem_sdiff.mpr ⟨hzR, fun hzI => ?_⟩, huz⟩
    have h0 := (Finset.mem_filter.mp hzI).2
    have hpz : 0 < degIn G R z := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huR, huz.symm⟩⟩
    omega
  obtain ⟨Q', hQ'_dom, hQ'_card⟩ := exists_min_domSet G R'
  have hQ'_ore : 2 * Q'.card ≤ R'.card := by rw [hQ'_card]; exact ore_domination_le_half G R' hR'_noIso
  by_cases hIso1 : Iso.card ≤ 1
  · let Q := insert v₀ (Iso ∪ Q')
    have hQ_dom : IsDomSet G K' Q := by
      refine ⟨Finset.insert_subset hv₀K' (Finset.union_subset
        (Subset.trans hIso_sub Finset.sdiff_subset)
        (Subset.trans hQ'_dom.1 (Subset.trans Finset.sdiff_subset Finset.sdiff_subset))), fun x hxK' => ?_⟩
      by_cases hxN : x ∈ N₀cl
      · rcases Finset.mem_insert.mp hxN with rfl | hxN₀
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr ⟨v₀, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hxN₀).2⟩
      · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hxK', hxN⟩
        by_cases hxI : x ∈ Iso
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ hxI))
        · rcases hQ'_dom.2 x (Finset.mem_sdiff.mpr ⟨hxR, hxI⟩) with h1 | ⟨y, hy, hadj⟩
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ h1))
          · exact Or.inr ⟨y, Finset.mem_insert_of_mem (Finset.mem_union_right _ hy), hadj⟩
    have hle := domNumOn_le_of_isDomSet G hQ_dom
    have hQc : Q.card ≤ 1 + Iso.card + Q'.card :=
      le_trans (Finset.card_insert_le _ _) (by have := Finset.card_union_le Iso Q'; omega)
    omega
  · have hIso_nbr_sub : ∀ u ∈ Iso, nbrIn G K' u ⊆ N₀ := fun u hu y hy => by
      rcases Finset.mem_filter.mp hy with ⟨hyK', huy⟩
      have huR := (Finset.mem_filter.mp hu).1
      have hu0 := (Finset.mem_filter.mp hu).2
      have hy_notR : y ∉ R := fun hyR => by
        have hp : 0 < degIn G R u := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyR, huy⟩⟩
        omega
      have hyNcl : y ∈ N₀cl := by
        by_contra hnot; exact hy_notR (Finset.mem_sdiff.mpr ⟨hyK', hnot⟩)
      rcases Finset.mem_insert.mp hyNcl with rfl | hyN₀
      · exfalso; exact (Finset.mem_sdiff.mp huR).2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huR).1, huy.symm⟩))
      · exact hyN₀
    have hsum_deg_Iso : 3 * Iso.card - 2 ≤ ∑ u ∈ Iso, degIn G K' u := by
      have hsub_def : ∑ u ∈ Iso, (3 - degIn G K' u) ≤ 2 :=
        le_trans (Finset.sum_le_sum_of_subset (Subset.trans hIso_sub Finset.sdiff_subset)) hdef_le
      have hadd : ∑ u ∈ Iso, degIn G K' u + ∑ u ∈ Iso, (3 - degIn G K' u) = 3 * Iso.card := by
        rw [← Finset.sum_add_distrib]
        calc ∑ u ∈ Iso, (degIn G K' u + (3 - degIn G K' u))
            = ∑ _u ∈ Iso, 3 := Finset.sum_congr rfl (fun u hu => by
              have := hdeg_le u (Finset.sdiff_subset (hIso_sub hu)); omega)
          _ = 3 * Iso.card := by simp [mul_comm]
      omega
    have hdc : ∑ u ∈ Iso, degIn G K' u = ∑ y ∈ N₀, (Iso.filter (fun u => G.Adj u y)).card := by
      have h1 : ∀ u ∈ Iso, degIn G K' u = (N₀.filter (fun y => G.Adj u y)).card := fun u hu => by
        unfold degIn; congr 1; ext y; simp only [nbrIn, Finset.mem_filter]
        exact ⟨fun h => ⟨hIso_nbr_sub u hu (Finset.mem_filter.mpr h), h.2⟩, fun h => ⟨hN₀_sub h.1, h.2⟩⟩
      rw [Finset.sum_congr rfl h1]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    have hy_le2 : ∀ y ∈ N₀, (Iso.filter (fun u => G.Adj u y)).card ≤ 2 := fun y hy => by
      have hv0_in : v₀ ∈ nbrIn G K' y := Finset.mem_filter.mpr ⟨hv₀K', (Finset.mem_filter.mp hy).2.symm⟩
      have hsub : Iso.filter (fun u => G.Adj u y) ⊆ (nbrIn G K' y).erase v₀ := fun u hu => by
        rcases Finset.mem_filter.mp hu with ⟨huI, huy⟩
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.sdiff_subset (hIso_sub huI), huy.symm⟩⟩
        rintro rfl; exact (Finset.mem_sdiff.mp (hIso_sub huI)).2 (Finset.mem_insert_self _ _)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv0_in] at hle
      have hy3 : (nbrIn G K' y).card ≤ 3 := hdeg_le y (hN₀_sub hy)
      omega
    have hsum_le6 : ∑ y ∈ N₀, (Iso.filter (fun u => G.Adj u y)).card ≤ 6 := by
      calc ∑ y ∈ N₀, (Iso.filter (fun u => G.Adj u y)).card
          ≤ ∑ _y ∈ N₀, 2 := Finset.sum_le_sum hy_le2
        _ = 6 := by simp [hN₀_card]
    have hIso_eq2 : Iso.card = 2 := by omega
    have hex_y0 : ∃ y₀ ∈ N₀, 2 ≤ (Iso.filter (fun u => G.Adj u y₀)).card := by
      by_contra hno; push Not at hno
      have hle3 : ∑ y ∈ N₀, (Iso.filter (fun u => G.Adj u y)).card ≤ 3 := by
        calc ∑ y ∈ N₀, (Iso.filter (fun u => G.Adj u y)).card
            ≤ ∑ _y ∈ N₀, 1 := Finset.sum_le_sum (fun y hy => by have := hno y hy; omega)
          _ = 3 := by simp [hN₀_card]
      omega
    obtain ⟨y₀, hy₀N₀, hy₀2⟩ := hex_y0
    have hy₀_all : ∀ u ∈ Iso, G.Adj y₀ u := fun u hu => by
      have hsub : Iso.filter (fun u => G.Adj u y₀) ⊆ Iso := Finset.filter_subset _ _
      have heq : Iso.filter (fun u => G.Adj u y₀) = Iso :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hu' : u ∈ Iso.filter (fun u => G.Adj u y₀) := heq.symm ▸ hu
      exact (Finset.mem_filter.mp hu').2.symm
    let Q := insert v₀ (insert y₀ Q')
    have hQ_dom : IsDomSet G K' Q := by
      refine ⟨Finset.insert_subset hv₀K' (Finset.insert_subset (hN₀_sub hy₀N₀)
        (Subset.trans hQ'_dom.1 (Subset.trans Finset.sdiff_subset Finset.sdiff_subset))), fun x hxK' => ?_⟩
      by_cases hxN : x ∈ N₀cl
      · rcases Finset.mem_insert.mp hxN with rfl | hxN₀
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr ⟨v₀, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hxN₀).2⟩
      · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hxK', hxN⟩
        by_cases hxI : x ∈ Iso
        · exact Or.inr ⟨y₀, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hy₀_all x hxI⟩
        · rcases hQ'_dom.2 x (Finset.mem_sdiff.mpr ⟨hxR, hxI⟩) with h1 | ⟨y, hy, hadj⟩
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1))
          · exact Or.inr ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy), hadj⟩
    have hle := domNumOn_le_of_isDomSet G hQ_dom
    have hQc : Q.card ≤ 2 + Q'.card := by
      dsimp only [Q]
      have h1 := Finset.card_insert_le v₀ (insert y₀ Q')
      have h2 := Finset.card_insert_le y₀ Q'
      omega
    omega

/-- **Full Cubic Bridge Domination Theorem (`D = 3, b = 1, w ≥ 3 → γ(K) ≤ w - 1`)**:
For any `LovaszComp G 3 1 2 K` with `K.card = 2 * w + 1` and `3 ≤ w`, `domNumOn G K ≤ w - 1`! -/
theorem cubic_bridge_domination_full {N w : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (hcomp : LovaszComp G 3 1 2 K) (hcard : K.card = 2 * w + 1) (hw : 3 ≤ w) :
    domNumOn G K ≤ w - 1 := by
  have hdeg_le : ∀ v ∈ K, degIn G K v ≤ 3 := fun v hv => by
    rw [← hcomp.hdeg_G v hv, ← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card (fun u hu => (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hu).2)
  have hb_eq : bdryDef G 3 K = 1 := by
    have h1 := hcomp.hb_le; have h2 := hcomp.hb_par; omega
  have hex_u0 : ∃ u₀ ∈ K, degIn G K u₀ = 2 ∧ ∀ v ∈ K.erase u₀, degIn G K v = 3 := by
    have hne_pos : ∃ u₀ ∈ K, 1 ≤ 3 - degIn G K u₀ := by
      by_contra hno; push Not at hno
      have h0 : bdryDef G 3 K = 0 := Finset.sum_eq_zero (fun v hv => by have := hno v hv; omega)
      omega
    obtain ⟨u₀, hu₀K, hu₀pos⟩ := hne_pos
    have hsplit := Finset.add_sum_erase K (fun v => 3 - degIn G K v) hu₀K
    change (3 - degIn G K u₀) + ∑ v ∈ K.erase u₀, (3 - degIn G K v) = bdryDef G 3 K at hsplit
    have hu₀2 : degIn G K u₀ = 2 := by have := hdeg_le u₀ hu₀K; omega
    have hrest0 : ∑ v ∈ K.erase u₀, (3 - degIn G K v) = 0 := by omega
    refine ⟨u₀, hu₀K, hu₀2, fun v hv => ?_⟩
    have hv0 := Finset.sum_eq_zero_iff.mp hrest0 v hv
    have := hdeg_le v (Finset.mem_of_mem_erase hv); omega
  obtain ⟨u₀, hu₀K, hu₀deg, hrest_deg⟩ := hex_u0
  obtain ⟨v₁, hv₁_nb⟩ := Finset.card_pos.mp (show 0 < (nbrIn G K u₀).card by change 0 < degIn G K u₀; omega)
  have hv₁K : v₁ ∈ K := (Finset.mem_filter.mp hv₁_nb).1
  have hu₀v₁ : G.Adj u₀ v₁ := (Finset.mem_filter.mp hv₁_nb).2
  have hv₁_ne : v₁ ≠ u₀ := (G.ne_of_adj hu₀v₁).symm
  have hv₁deg : degIn G K v₁ = 3 := hrest_deg v₁ (Finset.mem_erase.mpr ⟨hv₁_ne, hv₁K⟩)
  let N₁ := nbrIn G K v₁
  let N₁cl := insert v₁ N₁
  have hN₁_card : N₁.card = 3 := hv₁deg
  have hN₁_sub : N₁ ⊆ K := nbrIn_subset G K v₁
  have hN₁cl_sub : N₁cl ⊆ K := Finset.insert_subset hv₁K hN₁_sub
  have hu₀_in_N₁ : u₀ ∈ N₁ := Finset.mem_filter.mpr ⟨hu₀K, hu₀v₁.symm⟩
  have hN₁cl_card : N₁cl.card = 4 := by
    rw [Finset.card_insert_of_notMem (notMem_nbrIn_self G K v₁), hN₁_card]
  let R := K \ N₁cl
  have hR_card : R.card = 2 * w - 3 := by rw [Finset.card_sdiff_of_subset hN₁cl_sub, hcard, hN₁cl_card]; omega
  have hR_deg3 : ∀ x ∈ R, degIn G K x = 3 := fun x hx => by
    have hxK := (Finset.mem_sdiff.mp hx).1
    have hxne : x ≠ u₀ := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem (h ▸ hu₀_in_N₁))
    exact hrest_deg x (Finset.mem_erase.mpr ⟨hxne, hxK⟩)
  let Iso := R.filter (fun x => degIn G R x = 0)
  let R' := R \ Iso
  have hIso_sub : Iso ⊆ R := Finset.filter_subset _ _
  have hIso_nbr : ∀ x ∈ Iso, nbrIn G K x = N₁ := fun x hx => by
    have hxR := (Finset.mem_filter.mp hx).1
    have hx0 := (Finset.mem_filter.mp hx).2
    have hsub : nbrIn G K x ⊆ N₁ := fun y hy => by
      rcases Finset.mem_filter.mp hy with ⟨hyK, hxy⟩
      have hy_notR : y ∉ R := fun hyR => by
        have hp : 0 < degIn G R x := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyR, hxy⟩⟩
        omega
      have hyNcl : y ∈ N₁cl := by by_contra hnot; exact hy_notR (Finset.mem_sdiff.mpr ⟨hyK, hnot⟩)
      rcases Finset.mem_insert.mp hyNcl with rfl | hyN₁
      · exfalso; exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxR).1, hxy.symm⟩))
      · exact hyN₁
    exact Finset.eq_of_subset_of_card_le hsub (by change N₁.card ≤ degIn G K x; rw [hR_deg3 x hxR, hN₁_card])
  have hIso_le1 : Iso.card ≤ 1 := by
    have hsub : Iso ⊆ (nbrIn G K u₀).erase v₁ := fun x hx => by
      have hu₀_nb : u₀ ∈ nbrIn G K x := (hIso_nbr x hx).symm ▸ hu₀_in_N₁
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.sdiff_subset (hIso_sub hx), (Finset.mem_filter.mp hu₀_nb).2.symm⟩⟩
      rintro rfl; exact (Finset.mem_sdiff.mp (hIso_sub hx)).2 (Finset.mem_insert_self _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv₁_nb] at hle
    change Iso.card ≤ degIn G K u₀ - 1 at hle; omega
  by_cases hIso0 : Iso.card = 0
  · have hIso_emp : Iso = ∅ := Finset.card_eq_zero.mp hIso0
    have hR_noIso : ∀ x ∈ R, ∃ z ∈ R, G.Adj x z := fun x hx => by
      have hpos : 0 < degIn G R x := by
        by_contra h0; push Not at h0
        have : x ∈ Iso := Finset.mem_filter.mpr ⟨hx, by omega⟩
        rw [hIso_emp] at this; exact Finset.notMem_empty _ this
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      exact ⟨z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
    obtain ⟨Q_R, hQR_dom, hQR_card⟩ := exists_min_domSet G R
    have hQR_ore : 2 * Q_R.card ≤ R.card := by rw [hQR_card]; exact ore_domination_le_half G R hR_noIso
    let Q := insert v₁ Q_R
    have hQ_dom : IsDomSet G K Q := by
      refine ⟨Finset.insert_subset hv₁K (Subset.trans hQR_dom.1 Finset.sdiff_subset), fun x hxK => ?_⟩
      by_cases hxN : x ∈ N₁cl
      · rcases Finset.mem_insert.mp hxN with rfl | hxN₁
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr ⟨v₁, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hxN₁).2⟩
      · rcases hQR_dom.2 x (Finset.mem_sdiff.mpr ⟨hxK, hxN⟩) with h1 | ⟨y, hy, hadj⟩
        · exact Or.inl (Finset.mem_insert_of_mem h1)
        · exact Or.inr ⟨y, Finset.mem_insert_of_mem hy, hadj⟩
    have hle := domNumOn_le_of_isDomSet G hQ_dom
    have hQc : Q.card ≤ 1 + Q_R.card := by dsimp only [Q]; have := Finset.card_insert_le v₁ Q_R; omega
    omega
  · have hIso1 : Iso.card = 1 := by omega
    obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hIso1
    have hx₀I : x₀ ∈ Iso := hx₀_eq ▸ Finset.mem_singleton_self _
    have hx₀R : x₀ ∈ R := hIso_sub hx₀I
    have hx₀_nbr : nbrIn G K x₀ = N₁ := hIso_nbr x₀ hx₀I
    have hR'_card : R'.card = 2 * (w - 2) := by
      rw [Finset.card_sdiff_of_subset hIso_sub, hR_card, hIso1]; omega
    have hu₀_nbr_eq : nbrIn G K u₀ = {v₁, x₀} := by
      have hv₁_ne_x₀ : v₁ ≠ x₀ := fun h => (Finset.mem_sdiff.mp hx₀R).2 (h ▸ Finset.mem_insert_self _ _)
      have hsub : ({v₁, x₀} : Finset (Fin N)) ⊆ nbrIn G K u₀ := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hv₁_nb
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_filter.mpr ⟨Finset.sdiff_subset hx₀R, (Finset.mem_filter.mp (hx₀_nbr.symm ▸ hu₀_in_N₁)).2.symm⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hv₁_ne_x₀]; exact le_of_eq hu₀deg)).symm
    have hdef_R' : ∑ v ∈ R', (3 - degIn G R' v) ≤ 2 := by
      have hpt : ∀ v ∈ R', 3 - degIn G R' v = ((N₁.erase u₀).filter (fun y => G.Adj v y)).card := by
        intro v hv
        have hvR := (Finset.mem_sdiff.mp hv).1
        have hv3 := hR_deg3 v hvR
        have hdisj : Disjoint (nbrIn G R' v) ((N₁.erase u₀).filter (fun y => G.Adj v y)) := by
          rw [Finset.disjoint_left]; intro y h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).2
            (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase (Finset.mem_filter.mp h2).1))
        have hun : nbrIn G R' v ∪ (N₁.erase u₀).filter (fun y => G.Adj v y) = nbrIn G K v := by
          ext y; simp only [nbrIn, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro (⟨hyR', hvy⟩ | ⟨⟨_, hyN₁⟩, hvy⟩)
            · exact ⟨Finset.sdiff_subset (Finset.sdiff_subset hyR'), hvy⟩
            · exact ⟨hN₁_sub hyN₁, hvy⟩
          · rintro ⟨hyK, hvy⟩
            by_cases hyR' : y ∈ R'
            · exact Or.inl ⟨hyR', hvy⟩
            · right
              have hy_notR : y ∉ R := fun hyR => by
                have hyI : y ∈ Iso := by by_contra hnot; exact hyR' (Finset.mem_sdiff.mpr ⟨hyR, hnot⟩)
                have h0 := (Finset.mem_filter.mp hyI).2
                have hp : 0 < degIn G R y := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvR, hvy.symm⟩⟩
                omega
              have hyNcl : y ∈ N₁cl := by by_contra hnot; exact hy_notR (Finset.mem_sdiff.mpr ⟨hyK, hnot⟩)
              rcases Finset.mem_insert.mp hyNcl with rfl | hyN₁
              · exfalso; exact (Finset.mem_sdiff.mp hvR).2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvR).1, hvy.symm⟩))
              · refine ⟨⟨?_, hyN₁⟩, hvy⟩
                intro hyu; subst hyu
                have hv_in : v ∈ nbrIn G K y := Finset.mem_filter.mpr ⟨Finset.sdiff_subset hvR, hvy.symm⟩
                rw [hu₀_nbr_eq] at hv_in
                rcases Finset.mem_insert.mp hv_in with rfl | hvx0
                · exact (Finset.mem_sdiff.mp hvR).2 (Finset.mem_insert_self _ _)
                · exact (Finset.mem_sdiff.mp hv).2 (hx₀_eq.symm ▸ hvx0)
        have hlen := congrArg Finset.card hun
        rw [Finset.card_union_of_disjoint hdisj] at hlen
        change degIn G R' v + ((N₁.erase u₀).filter (fun y => G.Adj v y)).card = degIn G K v at hlen
        omega
      rw [Finset.sum_congr rfl hpt]
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      have hy_le1 : ∀ y ∈ N₁.erase u₀, (∑ v ∈ R', if G.Adj v y then 1 else 0) ≤ 1 := fun y hy => by
        rw [← Finset.card_filter]
        have hyN₁ := Finset.mem_of_mem_erase hy
        have hyne : y ≠ u₀ := (Finset.mem_erase.mp hy).1
        have hy3 : degIn G K y = 3 := hrest_deg y (Finset.mem_erase.mpr ⟨hyne, hN₁_sub hyN₁⟩)
        have hv₁_in : v₁ ∈ nbrIn G K y := Finset.mem_filter.mpr ⟨hv₁K, (Finset.mem_filter.mp hyN₁).2.symm⟩
        have hx₀_in : x₀ ∈ nbrIn G K y := Finset.mem_filter.mpr ⟨Finset.sdiff_subset hx₀R, (Finset.mem_filter.mp (hx₀_nbr.symm ▸ hyN₁)).2.symm⟩
        have hv₁_ne_x₀ : v₁ ≠ x₀ := fun h => (Finset.mem_sdiff.mp hx₀R).2 (h ▸ Finset.mem_insert_self _ _)
        have hpair : ({v₁, x₀} : Finset (Fin N)) ⊆ nbrIn G K y := Finset.insert_subset hv₁_in (Finset.singleton_subset_iff.mpr hx₀_in)
        have hsub : R'.filter (fun v => G.Adj v y) ⊆ nbrIn G K y \ {v₁, x₀} := fun v hv => by
          rcases Finset.mem_filter.mp hv with ⟨hvR', hvy⟩
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.sdiff_subset (Finset.sdiff_subset hvR'), hvy.symm⟩, ?_⟩
          intro hmem; rcases Finset.mem_insert.mp hmem with rfl | hvx
          · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvR').1).2 (Finset.mem_insert_self _ _)
          · exact (Finset.mem_sdiff.mp hvR').2 (hx₀_eq.symm ▸ hvx)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset hpair, Finset.card_pair hv₁_ne_x₀] at hle
        change (R'.filter (fun v => G.Adj v y)).card ≤ degIn G K y - 2 at hle; omega
      calc ∑ y ∈ N₁.erase u₀, ∑ v ∈ R', (if G.Adj v y then 1 else 0)
          ≤ ∑ _y ∈ N₁.erase u₀, 1 := Finset.sum_le_sum hy_le1
        _ = (N₁.erase u₀).card := by simp
        _ = 2 := by rw [Finset.card_erase_of_mem hu₀_in_N₁, hN₁_card]
    by_cases hw3 : w = 3
    · exfalso
      have hcard2 : R'.card = 2 := by omega
      have hge2 : ∀ v ∈ R', 2 ≤ 3 - degIn G R' v := fun v hv => by
        have hsub : nbrIn G R' v ⊆ R'.erase v := fun z hz =>
          Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hz).2).symm, (Finset.mem_filter.mp hz).1⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv, hcard2] at hle
        change degIn G R' v ≤ 1 at hle; omega
      have h4 : 4 ≤ ∑ v ∈ R', (3 - degIn G R' v) := by
        calc 4 = ∑ _v ∈ R', 2 := by simp [hcard2]
          _ ≤ _ := Finset.sum_le_sum hge2
      omega
    · have hR'_deg_le : ∀ v ∈ R', degIn G R' v ≤ 3 := fun v hv =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Subset.trans Finset.sdiff_subset Finset.sdiff_subset)))
          (le_of_eq (hR_deg3 v (Finset.mem_sdiff.mp hv).1))
      have hdom_R' := even_cubic_def_le_two_domination G R' hR'_card (by omega) hR'_deg_le hdef_R'
      obtain ⟨Q', hQ'_dom, hQ'_card⟩ := exists_min_domSet G R'
      let Q := insert v₁ (insert x₀ Q')
      have hQ_dom : IsDomSet G K Q := by
        refine ⟨Finset.insert_subset hv₁K (Finset.insert_subset (Finset.sdiff_subset hx₀R)
          (Subset.trans hQ'_dom.1 (Subset.trans Finset.sdiff_subset Finset.sdiff_subset))), fun x hxK => ?_⟩
        by_cases hxN : x ∈ N₁cl
        · rcases Finset.mem_insert.mp hxN with rfl | hxN₁
          · exact Or.inl (Finset.mem_insert_self _ _)
          · exact Or.inr ⟨v₁, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hxN₁).2⟩
        · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hxK, hxN⟩
          by_cases hxI : x ∈ Iso
          · rw [hx₀_eq, Finset.mem_singleton] at hxI; subst hxI
            exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · rcases hQ'_dom.2 x (Finset.mem_sdiff.mpr ⟨hxR, hxI⟩) with h1 | ⟨y, hy, hadj⟩
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1))
            · exact Or.inr ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy), hadj⟩
      have hle := domNumOn_le_of_isDomSet G hQ_dom
      have hQc : Q.card ≤ 2 + Q'.card := by
        dsimp only [Q]
        have h1 := Finset.card_insert_le v₁ (insert x₀ Q')
        have h2 := Finset.card_insert_le x₀ Q'
        omega
      omega

/-! ### 1C. `dkFam` Layer-Width Shift, Parity Constraints, and `exactRemSeq` Analytic Lower Bounds -/

/-- Exact layer-width shift identity for `dkFam`:
`targetLFam (dkFam n m (d + Δ) k) = ∑ h ∈ Icc 1 (ellFam (dkFam n m d k) 2), (layerW (dkFam n m d k) h - Δ)`! -/
theorem targetLFam_dkFam_shift {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) (d k Δ : ℕ) :
    targetLFam (dkFam n m (d + Δ) k) =
      ∑ h ∈ Finset.Icc 1 (ellFam (dkFam n m d k) 2), (layerW (dkFam n m d k) h - Δ) := by
  induction Δ with
  | zero =>
    simp only [Nat.add_zero, Nat.sub_zero]
    exact targetLFam_eq_sum_layerW (isValidFam_dkFam hn hm d k)
  | succ Δ ih =>
    -- Prove directly from `ellFam (dkFam n m (d + Δ) k) r = ellFam (dkFam n m d k) (r + Δ)`!
    have hell_shift : ∀ (t : ℕ) (r : ℕ), 2 ≤ r →
        ellFam (dkFam n m (d + t) k) r = ellFam (dkFam n m d k) (r + t) := by
      intro t; induction t with
      | zero => intro r _; simp
      | succ t iht =>
        intro r hr
        have hstep := step1Fam_dkFam hn hm (d + t) k
        have hval := isValidFam_dkFam hn hm (d + t) k
        have heq : d + (t + 1) = (d + t) + 1 := by omega
        rw [heq, ← hstep, ellFam_step1Fam hval hr, iht (r + 1) (by omega)]
        congr 1; omega
    -- Compute `targetLFam (dkFam n m (d + (Δ + 1)) k)` via `layerW`:
    set F := dkFam n m d k
    set F' := dkFam n m (d + (Δ + 1)) k
    have hF := isValidFam_dkFam hn hm d k
    have hF' := isValidFam_dkFam hn hm (d + (Δ + 1)) k
    have hlen_le : lenFam F' ≤ lenFam F := by
      have haux : ∀ t, lenFam (dkFam n m (d + t) k) ≤ lenFam (dkFam n m d k) := by
        intro t; induction t with
        | zero => simp
        | succ t iht =>
          have heq : d + (t + 1) = (d + t) + 1 := by omega
          rw [heq, ← step1Fam_dkFam hn hm (d + t) k]
          exact le_trans (lenFam_step1Fam_le _) (le_trans (Nat.sub_le _ _) iht)
      exact haux (Δ + 1)
    rw [targetLFam_eq_sum_of_ge (M := lenFam F + 1) (by omega)]
    have hrewrite : ∀ r ∈ Finset.Icc 2 (lenFam F + 1),
        ellFam F' r = ∑ h ∈ Finset.Icc 1 (ellFam F 2), if h ≤ ellFam F (r + (Δ + 1)) then 1 else 0 := by
      intro r hr
      have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [hell_shift (Δ + 1) r hr2, Finset.sum_boole, Nat.cast_id]
      have hbd : ellFam F (r + (Δ + 1)) ≤ ellFam F 2 := ellFam_antitone hF (by omega) (by omega)
      have hflt : (Finset.Icc 1 (ellFam F 2)).filter (fun h => h ≤ ellFam F (r + (Δ + 1))) =
          Finset.Icc 1 (ellFam F (r + (Δ + 1))) := by
        ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hflt, Nat.card_Icc]; omega
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h hh => ?_)
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    rw [Finset.sum_boole, Nat.cast_id]
    unfold layerW
    set S := (Finset.Icc 2 (lenFam F + 1)).filter (fun r => h ≤ ellFam F r)
    set S' := (Finset.Icc 2 (lenFam F + 1)).filter (fun r => h ≤ ellFam F (r + (Δ + 1)))
    have himg : S'.image (fun r => r + (Δ + 1)) = S.filter (fun u => 2 + (Δ + 1) ≤ u) := by
      ext u; simp only [S', S, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨r, ⟨⟨hr1, hr2⟩, hle⟩, rfl⟩
        have hu_le : r + (Δ + 1) ≤ lenFam F + 1 := by
          by_contra hgt; push Not at hgt
          have h0 := ellFam_eq_zero_of_gt (F := F) (k := r + (Δ + 1)) (by omega)
          omega
        exact ⟨⟨⟨by omega, hu_le⟩, hle⟩, by omega⟩
      · rintro ⟨⟨⟨hu1, hu2⟩, hle⟩, huge⟩
        refine ⟨u - (Δ + 1), ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have : u - (Δ + 1) + (Δ + 1) = u := by omega
        rw [this]; exact hle
    have hcard_S' : S'.card = (S.filter (fun u => 2 + (Δ + 1) ≤ u)).card := by
      rw [← himg, Finset.card_image_of_injective _ (fun x y h => by omega)]
    rw [hcard_S']
    have hS_down : ∀ a b, 2 ≤ a → a ≤ b → b ∈ S → a ∈ S := fun a b ha hab hb => by
      rcases Finset.mem_filter.mp hb with ⟨hbI, hbh⟩
      have hb2 := (Finset.mem_Icc.mp hbI).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha, by omega⟩, le_trans hbh (ellFam_antitone hF ha hab)⟩
    have hS_eq : S = Finset.Icc 2 (S.card + 1) := by
      by_cases hSe : S = ∅
      · rw [hSe]; simp [Finset.Icc_eq_empty]
      · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
        have hmax := Finset.max'_mem S hne
        have h2_le : 2 ≤ S.max' hne := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmax).1).1
        have heq_m : S = Finset.Icc 2 (S.max' hne) := by
          ext x; constructor
          · intro hx; exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1, Finset.le_max' S x hx⟩
          · intro hx; rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩; exact hS_down x (S.max' hne) h1 h2 hmax
        have hcm : S.card = (Finset.Icc 2 (S.max' hne)).card := congrArg Finset.card heq_m
        rw [Nat.card_Icc] at hcm
        have hmax_eq : S.max' hne = S.card + 1 := by omega
        exact heq_m.trans (by rw [hmax_eq])
    have hflt_eq : S.filter (fun u => 2 + (Δ + 1) ≤ u) = Finset.Icc (2 + (Δ + 1)) (S.card + 1) := by
      have hS_mem : ∀ u, u ∈ S ↔ 2 ≤ u ∧ u ≤ S.card + 1 := fun u => by
        conv_lhs => rw [hS_eq]
        exact Finset.mem_Icc
      ext u; simp only [Finset.mem_filter, Finset.mem_Icc, hS_mem]; omega
    rw [hflt_eq, Nat.card_Icc]; omega

/-- **Even-`D` `k = 0` Lemma**: If `G → dkFam n m d k`, `Δ(G) ≤ D := ellFam (dkFam n m d k) 2 - 1`,
`3 ≤ D`, and `Even D`, then **`k = 0`**! -/
theorem dkFam_even_D_k_zero {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hD : 3 ≤ ellFam (dkFam n m d k) 2 - 1)
    (hdeg : ∀ v : Fin N, G.degree v ≤ ellFam (dkFam n m d k) 2 - 1)
    (hDeven : Even (ellFam (dkFam n m d k) 2 - 1)) :
    k = 0 := by
  set F := dkFam n m d k
  set D := ellFam F 2 - 1
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ellFam F 2 = 0 := by simp [ellFam, hemp]
    omega
  obtain ⟨p, hpF, hpmax⟩ := Finset.exists_mem_eq_sup F hFne (fun q : List ℕ × List ℕ => ellPair q.1 q.2 2)
  have hp_valid := isValidFam_dkFam hn hm d k p hpF
  have ha1 := isValidSeq_length_pos hp_valid.1
  have hb1 := isValidSeq_length_pos hp_valid.2
  have hp_ell : ellPair p.1 p.2 2 = p.1[0] + p.2[0] - 1 := by
    unfold ellPair ell
    have hfilt : Finset.univ.filter (fun ij : Fin p.1.length × Fin p.2.length => ij.1.val + 1 + (ij.2.val + 1) = 2) =
        {(⟨0, ha1⟩, ⟨0, hb1⟩)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sup_singleton]; rfl
  have hsum_ab : p.1[0] + p.2[0] = D + 2 := by
    have hp1_pos := isValidSeq_pos hp_valid.1 ⟨0, ha1⟩
    have hp2_pos := isValidSeq_pos hp_valid.2 ⟨0, hb1⟩
    have : ellFam F 2 = ellPair p.1 p.2 2 := hpmax
    omega
  have hp1_leD : p.1[0] ≤ D := (head_le_of_arrows_deg_le hp_valid.1 hp_valid.2 hdeg (hG p hpF)).1
  have hp2_leD : p.2[0] ≤ D := (head_le_of_arrows_deg_le hp_valid.1 hp_valid.2 hdeg (hG p hpF)).2
  have hno_odd_odd : ∀ q ∈ F, ∀ (hq1 : 1 ≤ q.1.length) (hq2 : 1 ≤ q.2.length),
      q.1[0] + q.2[0] = D + 2 → ¬ (Odd q.1[0] ∧ Odd q.2[0]) := by
    intro q hqF hq1 hq2 hqsum ⟨ho1, ho2⟩
    rcases ho1 with ⟨p0, hp0⟩; rcases ho2 with ⟨q0, hq0⟩
    have hcol := hasABColoring_even_even G p0 q0 (fun v => by have := hdeg v; omega)
    rcases hcol with ⟨R, hRle, hRdeg, hBdeg⟩
    rcases hG q hqF R hRle with hred | hblue
    · obtain ⟨c⟩ := hred
      have hdegR := hRdeg (c ⟨⟨0, hq1⟩, 0⟩)
      have hge : q.1[0] ≤ R.degree (c ⟨⟨0, hq1⟩, 0⟩) := by
        rw [← R.card_neighborFinset_eq_degree]
        let f : Fin q.1[0] → Fin N := fun k => c ⟨⟨0, hq1⟩, ⟨k.val + 1, by simp only [Fin.getElem_fin]; omega⟩⟩
        have hinj : Function.Injective f := fun k₁ k₂ hk => by
          have h1 := c.injective hk
          have h2 := eq_of_heq (Sigma.mk.inj h1).2
          exact Fin.ext (by have := congrArg Fin.val h2; dsimp only at this; omega)
        have hsub : Finset.univ.image f ⊆ R.neighborFinset (c ⟨⟨0, hq1⟩, 0⟩) := by
          intro v hv; rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact c.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hc; exact hc
      omega
    · obtain ⟨c⟩ := hblue
      have hdegB := hBdeg (c ⟨⟨0, hq2⟩, 0⟩)
      have hge : q.2[0] ≤ (G \ R).degree (c ⟨⟨0, hq2⟩, 0⟩) := by
        rw [← (G \ R).card_neighborFinset_eq_degree]
        let f : Fin q.2[0] → Fin N := fun k => c ⟨⟨0, hq2⟩, ⟨k.val + 1, by simp only [Fin.getElem_fin]; omega⟩⟩
        have hinj : Function.Injective f := fun k₁ k₂ hk => by
          have h1 := c.injective hk
          have h2 := eq_of_heq (Sigma.mk.inj h1).2
          exact Fin.ext (by have := congrArg Fin.val h2; dsimp only at this; omega)
        have hsub : Finset.univ.image f ⊆ (G \ R).neighborFinset (c ⟨⟨0, hq2⟩, 0⟩) := by
          intro v hv; rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact c.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hc; exact hc
      omega
  have hp1_ev : Even p.1[0] := by
    by_contra hodd; rw [Nat.not_even_iff_odd] at hodd
    have hp2_odd : Odd p.2[0] := by rcases hDeven with ⟨r, hr⟩; rcases hodd with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
    exact hno_odd_odd p hpF ha1 hb1 hsum_ab ⟨hodd, hp2_odd⟩
  have hp2_ev : Even p.2[0] := by
    rcases hDeven with ⟨r, hr⟩; rcases hp1_ev with ⟨s, hs⟩; exact ⟨r + 1 - s, by omega⟩
  rcases mem_dkFam_iff.mp hpF with ⟨_, x, c, hxd, hck, hp1_eq, hp2_eq⟩
  by_contra hk0
  have hk_pos : 1 ≤ k := by omega
  by_cases hc_lt : c < k
  · set a' := dropSeqIter (n.drop x) (c + 1)
    set b' := dropSeqIter (m.drop (d - x)) (k - (c + 1))
    have hx_lt : x < n.length := by
      by_contra hge; push Not at hge
      have : p.1 = [] := by rw [hp1_eq, List.drop_eq_nil_iff.mpr (by omega)]; simp [dropSeqIter]
      exact hp_valid.1.1 this
    have hdx_lt : d - x < m.length := by
      by_contra hge; push Not at hge
      have : p.2 = [] := by rw [hp2_eq, List.drop_eq_nil_iff.mpr (by omega)]; simp [dropSeqIter]
      exact hp_valid.2.1 this
    have hn_drop := isValidSeq_drop hn x hx_lt
    have hm_drop := isValidSeq_drop hm (d - x) hdx_lt
    have ha'_eq : a' = dropSeq p.1 := by dsimp only [a']; rw [hp1_eq, dropSeqIter_succ]
    have ha'_pos : 1 ≤ a'.length := by
      rw [ha'_eq]
      have hp1_ge2 : 2 ≤ p.1[0] := by rcases hp1_ev with ⟨r, hr⟩; have := isValidSeq_pos hp_valid.1 ⟨0, ha1⟩; omega
      have hmem : p.1[0] - 1 ∈ dropSeq p.1 := by
        unfold dropSeq; exact List.mem_filterMap.mpr ⟨p.1[0], List.getElem_mem ha1, by simp [hp1_ge2]⟩
      exact List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
    have ha'_head : a'[0] = p.1[0] - 1 := by
      have h1 := (dropSeq_getElem_eq hp_valid.1.2.2 0 (by rw [← ha'_eq]; exact ha'_pos)).1
      simpa [ha'_eq] using h1
    have hb_eq : p.2 = dropSeq b' := by
      dsimp only [b']; rw [hp2_eq]
      have : k - c = (k - (c + 1)) + 1 := by omega
      rw [this, dropSeqIter_succ]
    have hb'_pos : 1 ≤ b'.length := by
      have := dropSeq_length_le b'; rw [← hb_eq] at this; omega
    have hb'_head : b'[0] = p.2[0] + 1 := by
      have hpw : b'.Pairwise (· ≥ ·) := dropSeqIter_pairwise hm_drop.2.2 _
      have hget := dropSeq_getElem_eq hpw 0 (by rw [← hb_eq]; exact hb1)
      have hget1 : p.2[0] = b'[0] - 1 := by simpa [hb_eq] using hget.1
      have hget2 : 2 ≤ b'[0] := hget.2
      omega
    have hqF : (a', b') ∈ F :=
      mem_dkFam_iff.mpr ⟨⟨List.length_pos_iff.mp ha'_pos, List.length_pos_iff.mp hb'_pos⟩, x, c + 1, hxd, by omega, rfl, rfl⟩
    have ho1 : Odd a'[0] := by rw [ha'_head]; rcases hp1_ev with ⟨r, hr⟩; have := isValidSeq_pos hp_valid.1 ⟨0, ha1⟩; exact ⟨r - 1, by omega⟩
    have ho2 : Odd b'[0] := by rw [hb'_head]; rcases hp2_ev with ⟨r, hr⟩; exact ⟨r, by omega⟩
    exact hno_odd_odd (a', b') hqF ha'_pos hb'_pos (by dsimp only; omega) ⟨ho1, ho2⟩
  · set a' := dropSeqIter (n.drop x) (c - 1)
    set b' := dropSeqIter (m.drop (d - x)) (k - (c - 1))
    have hx_lt : x < n.length := by
      by_contra hge; push Not at hge
      have : p.1 = [] := by rw [hp1_eq, List.drop_eq_nil_iff.mpr (by omega)]; simp [dropSeqIter]
      exact hp_valid.1.1 this
    have hdx_lt : d - x < m.length := by
      by_contra hge; push Not at hge
      have : p.2 = [] := by rw [hp2_eq, List.drop_eq_nil_iff.mpr (by omega)]; simp [dropSeqIter]
      exact hp_valid.2.1 this
    have hn_drop := isValidSeq_drop hn x hx_lt
    have hm_drop := isValidSeq_drop hm (d - x) hdx_lt
    have ha_eq : p.1 = dropSeq a' := by
      dsimp only [a']; rw [hp1_eq]
      have : c = (c - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [dropSeqIter_succ]
    have ha'_pos : 1 ≤ a'.length := by
      have := dropSeq_length_le a'; rw [← ha_eq] at this; omega
    have ha'_head : a'[0] = p.1[0] + 1 := by
      have hpw : a'.Pairwise (· ≥ ·) := dropSeqIter_pairwise hn_drop.2.2 _
      have hget := dropSeq_getElem_eq hpw 0 (by rw [← ha_eq]; exact ha1)
      have hget1 : p.1[0] = a'[0] - 1 := by simpa [ha_eq] using hget.1
      have hget2 : 2 ≤ a'[0] := hget.2
      omega
    have hb'_eq : b' = dropSeq p.2 := by
      dsimp only [b']; rw [hp2_eq]
      have : k - (c - 1) = (k - c) + 1 := by omega
      rw [this, dropSeqIter_succ]
    have hb'_pos : 1 ≤ b'.length := by
      rw [hb'_eq]
      have hp2_ge2 : 2 ≤ p.2[0] := by rcases hp2_ev with ⟨r, hr⟩; have := isValidSeq_pos hp_valid.2 ⟨0, hb1⟩; omega
      have hmem : p.2[0] - 1 ∈ dropSeq p.2 := by
        unfold dropSeq; exact List.mem_filterMap.mpr ⟨p.2[0], List.getElem_mem hb1, by simp [hp2_ge2]⟩
      exact List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
    have hb'_head : b'[0] = p.2[0] - 1 := by
      have h1 := (dropSeq_getElem_eq hp_valid.2.2.2 0 (by rw [← hb'_eq]; exact hb'_pos)).1
      simpa [hb'_eq] using h1
    have hqF : (a', b') ∈ F :=
      mem_dkFam_iff.mpr ⟨⟨List.length_pos_iff.mp ha'_pos, List.length_pos_iff.mp hb'_pos⟩, x, c - 1, hxd, by omega, rfl, rfl⟩
    have ho1 : Odd a'[0] := by rw [ha'_head]; rcases hp1_ev with ⟨r, hr⟩; exact ⟨r, by omega⟩
    have ho2 : Odd b'[0] := by rw [hb'_head]; rcases hp2_ev with ⟨r, hr⟩; have := isValidSeq_pos hp_valid.2 ⟨0, hb1⟩; exact ⟨r - 1, by omega⟩
    exact hno_odd_odd (a', b') hqF ha'_pos hb'_pos (by dsimp only; omega) ⟨ho1, ho2⟩

/-! ### 1D. Analytic Lower Bounds on `exactRemSeq` and `layerW` -/

lemma greedyAbsorbCount_le_c (L : List ℕ) (v c : ℕ) : greedyAbsorbCount L v c ≤ c := by
  induction L generalizing v c with
  | nil => simp [greedyAbsorbCount]
  | cons s rest ih =>
    cases c with
    | zero => simp [greedyAbsorbCount]
    | succ c =>
      simp only [greedyAbsorbCount]; split_ifs
      · have := ih (v - (s + 1)) c; omega
      · omega

lemma greedyAbsorbCount_le_div {L : List ℕ} {z : ℕ} (hL : ∀ s ∈ L, z ≤ s) (v c : ℕ) :
    greedyAbsorbCount L v c * (z + 1) ≤ v := by
  induction L generalizing v c with
  | nil => simp [greedyAbsorbCount]
  | cons s rest ih =>
    cases c with
    | zero => simp [greedyAbsorbCount]
    | succ c =>
      simp only [greedyAbsorbCount]; split_ifs with h
      · have hs : z ≤ s := hL s (List.mem_cons_self ..)
        have hih := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) (v - (s + 1)) c
        have hmul : (1 + greedyAbsorbCount rest (v - (s + 1)) c) * (z + 1) =
            greedyAbsorbCount rest (v - (s + 1)) c * (z + 1) + (z + 1) := by ring
        omega
      · simp

lemma remCountAt_ge_sub_c (a : List ℕ) (v c D z : ℕ) (hza : z ≤ a.headD 0) :
    countGe a z - c ≤ remCountAt a v c D 0 z := by
  unfold remCountAt
  have hmem : z ∈ Finset.Icc z (a.headD 0) := Finset.mem_Icc.mpr ⟨le_rfl, hza⟩
  have hle := Finset.le_sup (f := fun u => countGe a u - greedyAbsorbCount (eligList a u D 0) v c) hmem
  have hc := greedyAbsorbCount_le_c (eligList a z D 0) v c
  omega

lemma remCountAt_ge_sub_div (a : List ℕ) (v c D z : ℕ) (hza : z ≤ a.headD 0) :
    countGe a z - v / (z + 1) ≤ remCountAt a v c D 0 z := by
  unfold remCountAt
  have hmem : z ∈ Finset.Icc z (a.headD 0) := Finset.mem_Icc.mpr ⟨le_rfl, hza⟩
  have hle := Finset.le_sup (f := fun u => countGe a u - greedyAbsorbCount (eligList a u D 0) v c) hmem
  have hge_z : ∀ s ∈ eligList a z D 0, z ≤ s := fun s hs => by
    unfold eligList at hs
    have hp := (List.mergeSort_perm _ _).subset hs
    rw [List.mem_append] at hp
    rcases hp with h1 | h2
    · have h1' := (List.mergeSort_perm _ _).subset h1
      have := (List.mem_filter.mp h1').2; simp only [decide_eq_true_eq] at this; exact this.1
    · have h2' := (List.mergeSort_perm _ _).subset (List.mem_of_mem_take h2)
      have := (List.mem_filter.mp h2').2; simp only [decide_eq_true_eq] at this; exact this.1
  have hmul := greedyAbsorbCount_le_div hge_z v c
  have hdiv : greedyAbsorbCount (eligList a z D 0) v c ≤ v / (z + 1) :=
    Nat.le_div_iff_mul_le (Nat.succ_pos z) |>.mpr hmul
  omega

/-- Lower bound on `layerW {(a, b)} (u + v - 1)` from `countGe a u` and `countGe b v`! -/
lemma layerW_singleton_ge_of_countGe {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    {u v : ℕ} (hu : 1 ≤ countGe a u) (hv : 1 ≤ countGe b v) :
    countGe a u + countGe b v - 1 ≤ layerW ({(a, b)} : Finset (List ℕ × List ℕ)) (u + v - 1) := by
  set Au := countGe a u
  set Bv := countGe b v
  have hAu_le : Au ≤ a.length := List.length_filter_le _ _
  have hBv_le : Bv ≤ b.length := List.length_filter_le _ _
  have ha_ge : ∀ (i : Fin a.length), i.val < Au → u ≤ a[i] := fun i hi => by
    by_contra hlt; push Not at hlt
    have hsub : Finset.univ.filter (fun j : Fin a.length => u ≤ a[j]) ⊆ Finset.univ.filter (fun j : Fin a.length => j.val < i.val) :=
      fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        by_contra hge; push Not at hge
        have hanti := isValidSeq_antitone ha (show i ≤ j from hge)
        dsimp only at hanti
        have := (Finset.mem_filter.mp hj).2; omega⟩
    have hcard : (Finset.univ.filter (fun j : Fin a.length => j.val < i.val)).card = i.val := by
      have hbij : Finset.univ.filter (fun j : Fin a.length => j.val < i.val) =
          (Finset.range i.val).attach.image (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨fun h => ⟨j.val, Finset.mem_range.mpr h, Fin.ext rfl⟩,
               fun ⟨k, hk, hEq⟩ => by have hkr := Finset.mem_range.mp hk; have hv' : k = j.val := congrArg Fin.val hEq; omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
    have hle := Finset.card_le_card hsub
    rw [← countGe_eq_card_fin, hcard] at hle; omega
  have hb_ge : ∀ (j : Fin b.length), j.val < Bv → v ≤ b[j] := fun j hj => by
    by_contra hlt; push Not at hlt
    have hsub : Finset.univ.filter (fun r : Fin b.length => v ≤ b[r]) ⊆ Finset.univ.filter (fun r : Fin b.length => r.val < j.val) :=
      fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        by_contra hge; push Not at hge
        have hanti := isValidSeq_antitone hb (show j ≤ r from hge)
        dsimp only at hanti
        have := (Finset.mem_filter.mp hr).2; omega⟩
    have hcard : (Finset.univ.filter (fun r : Fin b.length => r.val < j.val)).card = j.val := by
      have hbij : Finset.univ.filter (fun r : Fin b.length => r.val < j.val) =
          (Finset.range j.val).attach.image (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨fun h => ⟨r.val, Finset.mem_range.mpr h, Fin.ext rfl⟩,
               fun ⟨k, hk, hEq⟩ => by have hkr := Finset.mem_range.mp hk; have hv' : k = r.val := congrArg Fin.val hEq; omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
    have hle := Finset.card_le_card hsub
    rw [← countGe_eq_card_fin, hcard] at hle; omega
  have hsub : Finset.Icc 2 (Au + Bv) ⊆
      (Finset.Icc 2 (lenFam ({(a, b)} : Finset (List ℕ × List ℕ)) + 1)).filter
        (fun k => u + v - 1 ≤ ellFam ({(a, b)} : Finset (List ℕ × List ℕ)) k) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk2, hk_le⟩
    have hlen_eq : lenFam ({(a, b)} : Finset (List ℕ × List ℕ)) = a.length + b.length - 1 := by
      simp [lenFam]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk2, by omega⟩, ?_⟩
    simp only [ellFam, Finset.sup_singleton]
    let i0 : ℕ := min (k - 2) (Au - 1)
    let j0 : ℕ := k - 2 - i0
    have hi0 : i0 < a.length := by dsimp only [i0]; omega
    have hj0 : j0 < b.length := by dsimp only [i0, j0]; omega
    have hau := ha_ge ⟨i0, hi0⟩ (by dsimp only [i0]; omega)
    have hbv := hb_ge ⟨j0, hj0⟩ (by dsimp only [i0, j0]; omega)
    have hmem : ((⟨i0, hi0⟩ : Fin a.length), (⟨j0, hj0⟩ : Fin b.length)) ∈
        Finset.univ.filter (fun ij : Fin a.length × Fin b.length => ij.1.val + 1 + (ij.2.val + 1) = k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [i0, j0]; omega⟩
    have hle := Finset.le_sup (f := fun ij : Fin a.length × Fin b.length => a[ij.1] + b[ij.2] - 1) hmem
    unfold ellPair ell; dsimp only at hle hau hbv ⊢; omega
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  unfold layerW; omega

/-- Strict drop of `targetLFam` when passing from `(a, b) ∈ F` to `(a', b')` with `a' ≤ a, b' ≤ b`
(in `countGe`) and strictly smaller length or positive shift `r ≥ 1`! -/
lemma targetLFam_dkFam_lt_of_countGe_le {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F)
    {a b a' b' : List ℕ} (habF : (a, b) ∈ F) (ha' : IsValidSeq a') (hb' : IsValidSeq b') (r : ℕ)
    (hca : ∀ x, 1 ≤ x → countGe a' x ≤ countGe a x)
    (hcb : ∀ x, 1 ≤ x → countGe b' x ≤ countGe b x)
    (hstrict : a'.length + b'.length < a.length + b.length ∨ 1 ≤ r) :
    targetLFam (dkFam a' b' r 0) < targetLFam F := by
  have ha : IsValidSeq a := (hF (a, b) habF).1
  have hb : IsValidSeq b := (hF (a, b) habF).2
  have hlen_a : a'.length ≤ a.length := by
    have h1 := hca 1 le_rfl
    have hc1 : countGe a' 1 = a'.length := by
      rw [countGe_eq_card_fin]
      have : Finset.univ.filter (fun j : Fin a'.length => 1 ≤ a'[j]) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos ha' j
      rw [this, Finset.card_univ, Fintype.card_fin]
    have hc2 : countGe a 1 = a.length := by
      rw [countGe_eq_card_fin]
      have : Finset.univ.filter (fun j : Fin a.length => 1 ≤ a[j]) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos ha j
      rw [this, Finset.card_univ, Fintype.card_fin]
    omega
  have hlen_b : b'.length ≤ b.length := by
    have h1 := hcb 1 le_rfl
    have hc1 : countGe b' 1 = b'.length := by
      rw [countGe_eq_card_fin]
      have : Finset.univ.filter (fun j : Fin b'.length => 1 ≤ b'[j]) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos hb' j
      rw [this, Finset.card_univ, Fintype.card_fin]
    have hc2 : countGe b 1 = b.length := by
      rw [countGe_eq_card_fin]
      have : Finset.univ.filter (fun j : Fin b.length => 1 ≤ b[j]) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos hb j
      rw [this, Finset.card_univ, Fintype.card_fin]
    omega
  have hpt_a : ∀ (i : ℕ) (hi : i < a'.length), a'[i] ≤ a[i]'(lt_of_lt_of_le hi hlen_a) := by
    intro i hi
    by_contra hgt; push Not at hgt
    set x := a'[i]
    have hx1 : 1 ≤ x := isValidSeq_pos ha' ⟨i, hi⟩
    have hcr : i + 1 ≤ countGe a' x := by
      rw [countGe_eq_card_fin]
      have hsub : Finset.univ.filter (fun j : Fin a'.length => j.val ≤ i) ⊆ Finset.univ.filter (fun j : Fin a'.length => x ≤ a'[j]) :=
        fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, isValidSeq_antitone ha' (show j ≤ ⟨i, hi⟩ from (Finset.mem_filter.mp hj).2)⟩
      have hcard : (Finset.univ.filter (fun j : Fin a'.length => j.val ≤ i)).card = i + 1 := by
        have hbij : Finset.univ.filter (fun j : Fin a'.length => j.val ≤ i) =
            (Finset.range (i + 1)).attach.image (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          exact ⟨fun h => ⟨j.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩,
                 fun ⟨k, hk, hEq⟩ => by have hkr := Finset.mem_range.mp hk; have hv' : k = j.val := congrArg Fin.val hEq; omega⟩
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
      exact hcard ▸ Finset.card_le_card hsub
    have hca_le : countGe a x ≤ i := by
      rw [countGe_eq_card_fin]
      have hsub : Finset.univ.filter (fun j : Fin a.length => x ≤ a[j]) ⊆ Finset.univ.filter (fun j : Fin a.length => j.val < i) :=
        fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          by_contra hge; push Not at hge
          have hanti := isValidSeq_antitone ha (show ⟨i, lt_of_lt_of_le hi hlen_a⟩ ≤ j from hge)
          simp only [Fin.getElem_fin] at hanti
          have := (Finset.mem_filter.mp hj).2; simp only [Fin.getElem_fin] at this; omega⟩
      have hcard : (Finset.univ.filter (fun j : Fin a.length => j.val < i)).card = i := by
        have hbij : Finset.univ.filter (fun j : Fin a.length => j.val < i) =
            (Finset.range i).attach.image (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          exact ⟨fun h => ⟨j.val, Finset.mem_range.mpr h, Fin.ext rfl⟩,
                 fun ⟨k, hk, hEq⟩ => by have hkr := Finset.mem_range.mp hk; have hv' : k = j.val := congrArg Fin.val hEq; omega⟩
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
    have := hca x hx1; omega
  have hpt_b : ∀ (j : ℕ) (hj : j < b'.length), b'[j] ≤ b[j]'(lt_of_lt_of_le hj hlen_b) := by
    intro j hj
    by_contra hgt; push Not at hgt
    set x := b'[j]
    have hx1 : 1 ≤ x := isValidSeq_pos hb' ⟨j, hj⟩
    have hcr : j + 1 ≤ countGe b' x := by
      rw [countGe_eq_card_fin]
      have hsub : Finset.univ.filter (fun r : Fin b'.length => r.val ≤ j) ⊆ Finset.univ.filter (fun r : Fin b'.length => x ≤ b'[r]) :=
        fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, isValidSeq_antitone hb' (show r ≤ ⟨j, hj⟩ from (Finset.mem_filter.mp hr).2)⟩
      have hcard : (Finset.univ.filter (fun r : Fin b'.length => r.val ≤ j)).card = j + 1 := by
        have hbij : Finset.univ.filter (fun r : Fin b'.length => r.val ≤ j) =
            (Finset.range (j + 1)).attach.image (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          exact ⟨fun h => ⟨r.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩,
                 fun ⟨k, hk, hEq⟩ => by have hkr := Finset.mem_range.mp hk; have hv' : k = r.val := congrArg Fin.val hEq; omega⟩
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
      exact hcard ▸ Finset.card_le_card hsub
    have hcb_le : countGe b x ≤ j := by
      rw [countGe_eq_card_fin]
      have hsub : Finset.univ.filter (fun r : Fin b.length => x ≤ b[r]) ⊆ Finset.univ.filter (fun r : Fin b.length => r.val < j) :=
        fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          by_contra hge; push Not at hge
          have hanti := isValidSeq_antitone hb (show ⟨j, lt_of_lt_of_le hj hlen_b⟩ ≤ r from hge)
          simp only [Fin.getElem_fin] at hanti
          have := (Finset.mem_filter.mp hr).2; simp only [Fin.getElem_fin] at this; omega⟩
      have hcard : (Finset.univ.filter (fun r : Fin b.length => r.val < j)).card = j := by
        have hbij : Finset.univ.filter (fun r : Fin b.length => r.val < j) =
            (Finset.range j).attach.image (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          exact ⟨fun h => ⟨r.val, Finset.mem_range.mpr h, Fin.ext rfl⟩,
                 fun ⟨k, hk, hEq⟩ => by have hkr := Finset.mem_range.mp hk; have hv' : k = r.val := congrArg Fin.val hEq; omega⟩
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
    have := hcb x hx1; omega
  have hell_le : ∀ k, ellPair a' b' k ≤ ellFam F k := fun k => by
    have h1 : ellPair a' b' k ≤ ellPair a b k := by
      unfold ellPair ell
      refine Finset.sup_le (fun ⟨i, j⟩ hij => ?_)
      have hi' : i.val < a.length := lt_of_lt_of_le i.isLt hlen_a
      have hj' : j.val < b.length := lt_of_lt_of_le j.isLt hlen_b
      have hmem : ((⟨i.val, hi'⟩ : Fin a.length), (⟨j.val, hj'⟩ : Fin b.length)) ∈
          Finset.univ.filter (fun ij : Fin a.length × Fin b.length => ij.1.val + 1 + (ij.2.val + 1) = k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩
      have hle := Finset.le_sup (f := fun ij : Fin a.length × Fin b.length => a[ij.1] + b[ij.2] - 1) hmem
      have ha_p := hpt_a i.val i.isLt
      have hb_p := hpt_b j.val j.isLt
      simp only [Fin.getElem_fin] at hle ⊢; omega
    exact le_trans h1 (Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 k) habF)
  have hshift := targetLFam_dkFam_shift ha' hb' 0 0 r
  rw [Nat.zero_add, dkFam_zero_zero ha' hb'] at hshift
  have hF0_len : a.length + b.length - 1 ≤ lenFam F :=
    Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) habF
  have ha1 := isValidSeq_length_pos ha; have hb1 := isValidSeq_length_pos hb
  have ha'1 := isValidSeq_length_pos ha'; have hb'1 := isValidSeq_length_pos hb'
  have hsing_len : lenFam ({(a', b')} : Finset (List ℕ × List ℕ)) = a'.length + b'.length - 1 := by simp [lenFam]
  rcases hstrict with hlt_len | hr1
  · have hle_r : targetLFam (dkFam a' b' r 0) ≤ targetLFam ({(a', b')} : Finset (List ℕ × List ℕ)) := by
      rw [hshift, targetLFam_eq_sum_layerW (by intro q hq; rw [Finset.mem_singleton.mp hq]; exact ⟨ha', hb'⟩)]
      exact Finset.sum_le_sum (fun h _ => Nat.sub_le _ _)
    have hlt0 : targetLFam ({(a', b')} : Finset (List ℕ × List ℕ)) < targetLFam F := by
      rw [targetLFam_eq_sum_of_ge (M := lenFam F + 1) (by rw [hsing_len]; omega),
          targetLFam_eq_sum_of_ge (M := lenFam F + 1) le_rfl]
      refine Finset.sum_lt_sum (fun k _ => by simp only [ellFam, Finset.sup_singleton]; exact hell_le k) ?_
      refine ⟨a.length + b.length, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simp only [ellFam, Finset.sup_singleton]
      rw [ellPair_eq_zero_of_gt (by omega)]
      exact ellFam_pos_of_mem_Icc hF ⟨(a, b), habF⟩ (by omega) (by omega)
    omega
  · have hle0 : targetLFam ({(a', b')} : Finset (List ℕ × List ℕ)) ≤ targetLFam F := by
      rw [targetLFam_eq_sum_of_ge (M := lenFam F + 1) (by rw [hsing_len]; omega),
          targetLFam_eq_sum_of_ge (M := lenFam F + 1) le_rfl]
      exact Finset.sum_le_sum (fun k _ => by simp only [ellFam, Finset.sup_singleton]; exact hell_le k)
    have hlt_r : targetLFam (dkFam a' b' r 0) < targetLFam ({(a', b')} : Finset (List ℕ × List ℕ)) := by
      rw [hshift, targetLFam_eq_sum_layerW (by intro q hq; rw [Finset.mem_singleton.mp hq]; exact ⟨ha', hb'⟩)]
      have h1_mem : 1 ∈ Finset.Icc 1 (ellFam ({(a', b')} : Finset (List ℕ × List ℕ)) 2) := by
        refine Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩
        exact ellFam_pos_of_mem_Icc (by intro q hq; rw [Finset.mem_singleton.mp hq]; exact ⟨ha', hb'⟩)
          ⟨(a', b'), Finset.mem_singleton_self _⟩ le_rfl (by rw [hsing_len]; omega)
      have hW1_pos : 1 ≤ layerW ({(a', b')} : Finset (List ℕ × List ℕ)) 1 := by
        unfold layerW
        have h2_mem : 2 ∈ (Finset.Icc 2 (lenFam ({(a', b')} : Finset (List ℕ × List ℕ)) + 1)).filter
            (fun k => 1 ≤ ellFam ({(a', b')} : Finset (List ℕ × List ℕ)) k) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by rw [hsing_len]; omega⟩, ?_⟩
          exact ellFam_pos_of_mem_Icc (by intro q hq; rw [Finset.mem_singleton.mp hq]; exact ⟨ha', hb'⟩)
            ⟨(a', b'), Finset.mem_singleton_self _⟩ le_rfl (by rw [hsing_len]; omega)
        exact Finset.card_pos.mpr ⟨2, h2_mem⟩
      exact Finset.sum_lt_sum (fun h _ => Nat.sub_le _ _) ⟨1, h1_mem, by omega⟩
    omega

/-! ### 1E. Symmetry, Odd-`D` Branch-I Reduction, Vertex-Surplus, CPW Corollaries, and Zero-Boundary-Loss Matching Conservation -/

/-- Swapping `(n, m)` swaps every pair in `dkFam n m d k`. -/
lemma dkFam_swap (n m : List ℕ) (d k : ℕ) :
    dkFam m n d k = (dkFam n m d k).image Prod.swap := by
  ext ⟨a, b⟩
  simp only [Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, mem_dkFam_iff]
  constructor
  · rintro ⟨⟨ha, hb⟩, x, c, hxd, hck, ha_eq, hb_eq⟩
    refine ⟨b, a, ⟨⟨hb, ha⟩, d - x, k - c, by omega, by omega, ?_, ?_⟩, rfl, rfl⟩
    · exact hb_eq
    · rw [Nat.sub_sub_self hxd, Nat.sub_sub_self hck]; exact ha_eq
  · rintro ⟨b', a', ⟨⟨hb', ha'⟩, x, c, hxd, hck, hb'_eq, ha'_eq⟩, rfl, rfl⟩
    refine ⟨⟨ha', hb'⟩, d - x, k - c, by omega, by omega, ?_, ?_⟩
    · exact ha'_eq
    · rw [Nat.sub_sub_self hxd, Nat.sub_sub_self hck]; exact hb'_eq

lemma arrowsFam_dkFam_swap {N : ℕ} {G : SimpleGraph (Fin N)} (n m : List ℕ) (d k : ℕ)
    (hG : ArrowsFam G (dkFam n m d k)) :
    ArrowsFam G (dkFam m n d k) := by
  rw [dkFam_swap]
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
  exact arrows_symm (hG q hq)

lemma ellPair_swap (a b : List ℕ) (r : ℕ) : ellPair b a r = ellPair a b r := by
  unfold ellPair ell
  apply le_antisymm
  · refine Finset.sup_le (fun ⟨j, i⟩ hij => ?_)
    have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin a.length × Fin b.length => p.1.val + 1 + (p.2.val + 1) = r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hij).2; dsimp only at this ⊢; omega⟩
    have hle := Finset.le_sup (f := fun p : Fin a.length × Fin b.length => a[p.1] + b[p.2] - 1) hmem
    dsimp only at hle ⊢; omega
  · refine Finset.sup_le (fun ⟨i, j⟩ hij => ?_)
    have hmem : (j, i) ∈ Finset.univ.filter (fun p : Fin b.length × Fin a.length => p.1.val + 1 + (p.2.val + 1) = r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hij).2; dsimp only at this ⊢; omega⟩
    have hle := Finset.le_sup (f := fun p : Fin b.length × Fin a.length => b[p.1] + a[p.2] - 1) hmem
    dsimp only at hle ⊢; omega

lemma ellFam_dkFam_swap (n m : List ℕ) (d k r : ℕ) :
    ellFam (dkFam m n d k) r = ellFam (dkFam n m d k) r := by
  rw [dkFam_swap]; unfold ellFam
  rw [Finset.sup_image]
  refine Finset.sup_congr rfl (fun p _ => ellPair_swap p.1 p.2 r)

lemma lenFam_dkFam_swap (n m : List ℕ) (d k : ℕ) :
    lenFam (dkFam m n d k) = lenFam (dkFam n m d k) := by
  rw [dkFam_swap]; unfold lenFam
  rw [Finset.sup_image]
  refine Finset.sup_congr rfl (fun p _ => by dsimp only [Function.comp, Prod.swap]; omega)

lemma targetLFam_dkFam_swap (n m : List ℕ) (d k : ℕ) :
    targetLFam (dkFam m n d k) = targetLFam (dkFam n m d k) := by
  unfold targetLFam
  rw [lenFam_dkFam_swap]
  exact Finset.sum_congr rfl (fun r _ => ellFam_dkFam_swap n m d k r)

/-- **Odd-`D` (`D ≥ 5`) `k ≥ 1` Branch-I Reduction**:
If `Odd D`, `5 ≤ D`, `1 ≤ k`, and `(a, b) ∈ dkFam n m d k` has `a[0] = 2, b[0] = D`,
then `dkFam n m d k` ALSO contains a Pure Branch-I pair `(a', b')` with `a'[0] = 3, b'[0] = D - 1`! -/
theorem dkFam_odd_D_ge5_branch1 {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hD5 : 5 ≤ ellFam (dkFam n m d k) 2 - 1)
    (hdeg : ∀ v : Fin N, G.degree v ≤ ellFam (dkFam n m d k) 2 - 1)
    (hk1 : 1 ≤ k)
    {a b : List ℕ} (habF : (a, b) ∈ dkFam n m d k)
    (ha1 : 1 ≤ a.length) (hb1 : 1 ≤ b.length)
    (ha_head : a[0] = 2) (hb_head : b[0] = ellFam (dkFam n m d k) 2 - 1) :
    ∃ q ∈ dkFam n m d k, ∃ (hq1 : 1 ≤ q.1.length) (hq2 : 1 ≤ q.2.length),
      q.1[0] = 3 ∧ q.2[0] = ellFam (dkFam n m d k) 2 - 2 := by
  set F := dkFam n m d k
  set D := ellFam F 2 - 1
  rcases mem_dkFam_iff.mp habF with ⟨⟨ha_ne, hb_ne⟩, x, c, hxd, hck, ha_eq, hb_eq⟩
  dsimp only at ha_ne hb_ne ha_eq hb_eq
  have hx_lt : x < n.length := by
    by_contra hge; push Not at hge
    have : a = [] := by rw [ha_eq, List.drop_eq_nil_iff.mpr (by omega)]; simp [dropSeqIter]
    exact ha_ne this
  have hdx_lt : d - x < m.length := by
    by_contra hge; push Not at hge
    have : b = [] := by rw [hb_eq, List.drop_eq_nil_iff.mpr (by omega)]; simp [dropSeqIter]
    exact hb_ne this
  have hn_drop := isValidSeq_drop hn x hx_lt
  have hm_drop := isValidSeq_drop hm (d - x) hdx_lt
  -- First show `c = k` (otherwise `c + 1 ≤ k` gives `b'[0] = D + 1 > D`, impossible!).
  have hc_eq : c = k := by
    by_contra hne
    have hc_lt : c < k := by omega
    set a' := dropSeqIter (n.drop x) (c + 1)
    set b' := dropSeqIter (m.drop (d - x)) (k - (c + 1))
    have ha'_eq : a' = dropSeq a := by dsimp only [a']; rw [ha_eq, dropSeqIter_succ]
    have ha'_pos : 1 ≤ a'.length := by
      rw [ha'_eq]
      have hmem : 1 ∈ dropSeq a := by
        unfold dropSeq; exact List.mem_filterMap.mpr ⟨a[0], List.getElem_mem ha1, by simp [ha_head]⟩
      exact List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
    have hb_eq' : b = dropSeq b' := by
      dsimp only [b']; rw [hb_eq]
      have : k - c = (k - (c + 1)) + 1 := by omega
      rw [this, dropSeqIter_succ]
    have hb'_pos : 1 ≤ b'.length := by
      have := dropSeq_length_le b'; rw [← hb_eq'] at this; omega
    have hb'_head : b'[0] = D + 1 := by
      have hpw : b'.Pairwise (· ≥ ·) := dropSeqIter_pairwise hm_drop.2.2 _
      have hget := dropSeq_getElem_eq hpw 0 (by rw [← hb_eq']; exact hb1)
      have hget1 : b[0] = b'[0] - 1 := by simpa [hb_eq'] using hget.1
      have hget2 : 2 ≤ b'[0] := hget.2
      omega
    have hqF : (a', b') ∈ F :=
      mem_dkFam_iff.mpr ⟨⟨List.length_pos_iff.mp ha'_pos, List.length_pos_iff.mp hb'_pos⟩, x, c + 1, hxd, by omega, rfl, rfl⟩
    have hqv := isValidFam_dkFam hn hm d k (a', b') hqF
    have hleD := (head_le_of_arrows_deg_le hqv.1 hqv.2 hdeg (hG (a', b') hqF)).2
    dsimp only at hleD; omega
  -- Now `c = k ≥ 1`, so take `c' = c - 1` -> `(3, D - 1)`!
  set a' := dropSeqIter (n.drop x) (c - 1)
  set b' := dropSeqIter (m.drop (d - x)) (k - (c - 1))
  have ha_eq' : a = dropSeq a' := by
    dsimp only [a']; rw [ha_eq]
    have : c = (c - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [dropSeqIter_succ]
  have ha'_pos : 1 ≤ a'.length := by
    have := dropSeq_length_le a'; rw [← ha_eq'] at this; omega
  have ha'_head : a'[0] = 3 := by
    have hpw : a'.Pairwise (· ≥ ·) := dropSeqIter_pairwise hn_drop.2.2 _
    have hget := dropSeq_getElem_eq hpw 0 (by rw [← ha_eq']; exact ha1)
    have hget1 : a[0] = a'[0] - 1 := by simpa [ha_eq'] using hget.1
    have hget2 : 2 ≤ a'[0] := hget.2
    omega
  have hb'_eq : b' = dropSeq b := by
    dsimp only [b']; rw [hb_eq]
    have : k - (c - 1) = (k - c) + 1 := by omega
    rw [this, dropSeqIter_succ]
  have hb'_pos : 1 ≤ b'.length := by
    rw [hb'_eq]
    have hmem : D - 1 ∈ dropSeq b := by
      unfold dropSeq; exact List.mem_filterMap.mpr ⟨b[0], List.getElem_mem hb1, by simp [hb_head]; omega⟩
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
  have hb'_head : b'[0] = D - 1 := by
    have hbv := (isValidFam_dkFam hn hm d k (a, b) habF).2
    have h1 := (dropSeq_getElem_eq hbv.2.2 0 (by rw [← hb'_eq]; exact hb'_pos)).1
    have : b'[0] = b[0] - 1 := by simpa [hb'_eq] using h1
    omega
  have hqF : (a', b') ∈ F :=
    mem_dkFam_iff.mpr ⟨⟨List.length_pos_iff.mp ha'_pos, List.length_pos_iff.mp hb'_pos⟩, x, c - 1, hxd, by omega, rfl, rfl⟩
  exact ⟨(a', b'), hqF, ha'_pos, hb'_pos, ha'_head, by dsimp only; omega⟩

/-- **Vertex-Budget Surplus Lemma**:
If `a` is valid, `1 ≤ u ≤ a.headD 0`, and `v < ∑ x ∈ a.filter (u ≤ ·), (x + 1)`
(written as `(a.filter (fun x => decide (u ≤ x))).map (· + 1) |>.sum`),
then `1 ≤ remCountAt a v c D 0 u`! -/
lemma greedyAbsorbCount_lt_length_of_sum_gt (L : List ℕ) (v c : ℕ)
    (hv : v < (L.map (· + 1)).sum) :
    greedyAbsorbCount L v c < L.length := by
  induction L generalizing v c with
  | nil => simp at hv
  | cons s rest ih =>
    cases c with
    | zero => simp [greedyAbsorbCount]
    | succ c =>
      simp only [greedyAbsorbCount, List.length_cons]
      split_ifs with h
      · simp only [List.map_cons, List.sum_cons] at hv
        have := ih (v - (s + 1)) c (by omega)
        omega
      · omega

lemma remCountAt_ge_vertex_surplus {a : List ℕ} (ha : IsValidSeq a) {u v c D : ℕ}
    (hu : 1 ≤ u) (hua : u ≤ a.headD 0) (hD : a.headD 0 ≤ D)
    (hv : v < ((a.filter (fun x => decide (u ≤ x))).map (· + 1)).sum) :
    1 ≤ remCountAt a v c D 0 u := by
  unfold remCountAt
  have hmem : u ∈ Finset.Icc u (a.headD 0) := Finset.mem_Icc.mpr ⟨le_rfl, hua⟩
  have hle := Finset.le_sup (f := fun z => countGe a z - greedyAbsorbCount (eligList a z D 0) v c) hmem
  have helig_perm : (eligList a u D 0).Perm (a.filter (fun x => decide (u ≤ x))) := by
    unfold eligList
    have hgt_nil : (a.filter (fun x => decide (u ≤ x ∧ D < x))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      have hxle : x ≤ a.headD 0 := by
        have hlen := isValidSeq_length_pos ha
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have h0 : a.headD 0 = a[0] := by cases a with | nil => exact absurd rfl ha.1 | cons _ _ => rfl
        rw [h0]
        have := isValidSeq_antitone ha (show (⟨0, hlen⟩ : Fin a.length) ≤ ⟨i, hi⟩ from Nat.zero_le i)
        simpa using this
      simp only [decide_eq_true_eq, not_and, not_lt]; intro _; omega
    have hle_eq : a.filter (fun x => decide (u ≤ x ∧ x ≤ D)) = a.filter (fun x => decide (u ≤ x)) := by
      refine List.filter_congr (fun x hx => ?_)
      have hxle : x ≤ a.headD 0 := by
        have hlen := isValidSeq_length_pos ha
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have h0 : a.headD 0 = a[0] := by cases a with | nil => exact absurd rfl ha.1 | cons _ _ => rfl
        rw [h0]
        have := isValidSeq_antitone ha (show (⟨0, hlen⟩ : Fin a.length) ≤ ⟨i, hi⟩ from Nat.zero_le i)
        simpa using this
      simp only [decide_eq_decide]; exact ⟨fun h => h.1, fun h => ⟨h, le_trans hxle hD⟩⟩
    rw [hgt_nil, hle_eq]
    simp only [List.mergeSort_nil, List.take_nil, List.append_nil]
    exact (List.mergeSort_perm _ _).trans (List.mergeSort_perm _ _)
  have hsum_eq : ((eligList a u D 0).map (· + 1)).sum =
      ((a.filter (fun x => decide (u ≤ x))).map (· + 1)).sum :=
    (helig_perm.map (· + 1)).sum_eq
  have hlen_eq : (eligList a u D 0).length = countGe a u := by
    unfold countGe; exact helig_perm.length_eq
  have hlt := greedyAbsorbCount_lt_length_of_sum_gt (eligList a u D 0) v c (hsum_eq.symm ▸ hv)
  rw [hlen_eq] at hlt
  omega

/-- Every layer width `layerW F h` is the supremum of `layerW {p} h` over `p ∈ F`,
and is achieved by some pair `p ∈ F`! -/
lemma layerW_eq_sup_singleton {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (h : ℕ) (hh : 1 ≤ h) :
    layerW F h = F.sup (fun p => layerW ({p} : Finset (List ℕ × List ℕ)) h) := by
  have hW_eq_card : ∀ (F' : Finset (List ℕ × List ℕ)), IsValidFam F' →
      ∀ M, lenFam F' + 1 ≤ M →
      layerW F' h = ((Finset.Icc 2 M).filter (fun k => h ≤ ellFam F' k)).card := by
    intro F' hF' M hM
    unfold layerW
    congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hk⟩; exact ⟨⟨h1, by omega⟩, hk⟩
    · rintro ⟨⟨h1, h2⟩, hk⟩
      refine ⟨⟨h1, ?_⟩, hk⟩
      by_contra hgt; push Not at hgt
      have h0 : ellFam F' k = 0 := by
        apply Nat.eq_zero_of_le_zero
        unfold ellFam; refine Finset.sup_le (fun q hq => ?_)
        have hlenq : q.1.length + q.2.length - 1 ≤ lenFam F' :=
          Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1) hq
        exact le_of_eq (ellPair_eq_zero_of_gt (by omega))
      omega
  apply le_antisymm
  · by_cases h0 : layerW F h = 0
    · rw [h0]; exact Nat.zero_le _
    · have hS_ne : ((Finset.Icc 2 (lenFam F + 1)).filter (fun k => h ≤ ellFam F k)).Nonempty :=
        Finset.card_pos.mp (by unfold layerW at h0; omega)
      set kmax := ((Finset.Icc 2 (lenFam F + 1)).filter (fun k => h ≤ ellFam F k)).max' hS_ne
      have hkmax_mem := Finset.max'_mem _ hS_ne
      have hkmax_I := (Finset.mem_filter.mp hkmax_mem).1
      have hkmax_ell : h ≤ ellFam F kmax := (Finset.mem_filter.mp hkmax_mem).2
      have hFne : F.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have : ellFam F kmax = 0 := by simp [ellFam, hemp]
        omega
      obtain ⟨p, hpF, hpmax⟩ := Finset.exists_mem_eq_sup F hFne (fun q : List ℕ × List ℕ => ellPair q.1 q.2 kmax)
      have hp_ell : h ≤ ellPair p.1 p.2 kmax := by change ellFam F kmax = ellPair p.1 p.2 kmax at hpmax; omega
      have hp_valid : IsValidFam ({p} : Finset (List ℕ × List ℕ)) := fun q hq => by
        rw [Finset.mem_singleton.mp hq]; exact hF p hpF
      have hlen_p : lenFam ({p} : Finset (List ℕ × List ℕ)) ≤ lenFam F := by
        simp only [lenFam, Finset.sup_singleton]
        exact Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hpF
      have hsub : (Finset.Icc 2 (lenFam F + 1)).filter (fun k => h ≤ ellFam F k) ⊆
          (Finset.Icc 2 (lenFam F + 1)).filter (fun k => h ≤ ellFam ({p} : Finset (List ℕ × List ℕ)) k) := by
        intro k hk
        have hk_le : k ≤ kmax := Finset.le_max' _ k hk
        have hk_I := (Finset.mem_filter.mp hk).1
        refine Finset.mem_filter.mpr ⟨hk_I, ?_⟩
        have hanti := ellFam_antitone hp_valid (Finset.mem_Icc.mp hk_I).1 hk_le
        have : ellFam ({p} : Finset (List ℕ × List ℕ)) kmax = ellPair p.1 p.2 kmax := by simp [ellFam]
        omega
      have hle_p : layerW F h ≤ layerW ({p} : Finset (List ℕ × List ℕ)) h := by
        rw [hW_eq_card F hF (lenFam F + 1) le_rfl, hW_eq_card ({p}) hp_valid (lenFam F + 1) (by omega)]
        exact Finset.card_le_card hsub
      exact le_trans hle_p (Finset.le_sup (f := fun q => layerW ({q} : Finset (List ℕ × List ℕ)) h) hpF)
  · refine Finset.sup_le (fun p hpF => ?_)
    have hp_valid : IsValidFam ({p} : Finset (List ℕ × List ℕ)) := fun q hq => by
      rw [Finset.mem_singleton.mp hq]; exact hF p hpF
    have hlen_p : lenFam ({p} : Finset (List ℕ × List ℕ)) ≤ lenFam F := by
      simp only [lenFam, Finset.sup_singleton]
      exact Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hpF
    rw [hW_eq_card ({p}) hp_valid (lenFam F + 1) (by omega), hW_eq_card F hF (lenFam F + 1) le_rfl]
    refine Finset.card_le_card (fun k hk => ?_)
    rcases Finset.mem_filter.mp hk with ⟨hkI, hkell⟩
    refine Finset.mem_filter.mpr ⟨hkI, le_trans hkell ?_⟩
    simp only [ellFam, Finset.sup_singleton]
    exact Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 k) hpF

/-- Exact layer-width formula for a singleton pair `{(a, b)}`:
if `layerW {(a, b)} h ≥ 1`, there exist `u, v ≥ 1` with `u + v = h + 1`, `1 ≤ countGe a u`,
`1 ≤ countGe b v`, and `layerW {(a, b)} h = countGe a u + countGe b v - 1`! -/
lemma layerW_singleton_achieved {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b) {h : ℕ}
    (hh : 1 ≤ h) (hpos : 1 ≤ layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h) :
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧
      1 ≤ countGe a u ∧ 1 ≤ countGe b v ∧
      layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h = countGe a u + countGe b v - 1 := by
  set S := (Finset.Icc 2 (lenFam ({(a, b)} : Finset (List ℕ × List ℕ)) + 1)).filter
      (fun k => h ≤ ellFam ({(a, b)} : Finset (List ℕ × List ℕ)) k)
  have hSne : S.Nonempty := Finset.card_pos.mp hpos
  have hS_down : ∀ x y, 2 ≤ x → x ≤ y → y ∈ S → x ∈ S := fun x y hx hxy hy => by
    rcases Finset.mem_filter.mp hy with ⟨hyI, hyh⟩
    have hF : IsValidFam ({(a, b)} : Finset (List ℕ × List ℕ)) := fun q hq => by
      rw [Finset.mem_singleton.mp hq]; exact ⟨ha, hb⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx, by have := (Finset.mem_Icc.mp hyI).2; omega⟩,
      le_trans hyh (ellFam_antitone hF hx hxy)⟩
  set kmax := S.max' hSne
  have hkmax_mem := Finset.max'_mem S hSne
  have hkmax_2 : 2 ≤ kmax := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkmax_mem).1).1
  have hkmax_len : kmax ≤ a.length + b.length := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkmax_mem).1).2
    have h1 := isValidSeq_length_pos ha; have h2 := isValidSeq_length_pos hb
    simp only [lenFam, Finset.sup_singleton] at this; omega
  have hS_eq : S = Finset.Icc 2 kmax := by
    ext x; constructor
    · intro hx; exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1, Finset.le_max' S x hx⟩
    · intro hx; rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩; exact hS_down x kmax h1 h2 hkmax_mem
  have hW_eq : layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h = kmax - 1 := by
    change S.card = kmax - 1; rw [hS_eq, Nat.card_Icc]; omega
  have hkmax_ell : h ≤ ellPair a b kmax := by
    have := (Finset.mem_filter.mp hkmax_mem).2; simpa [ellFam] using this
  obtain ⟨i, j, hij, heq⟩ := ell_achieved (isValidSeq_length_pos ha) (isValidSeq_length_pos hb)
    (n := fun r => a[r]) (m := fun r => b[r]) hkmax_2 hkmax_len
  set u := a[i]; set v := b[j]
  have heq' : ellPair a b kmax = u + v - 1 := heq
  have hu1 : 1 ≤ u := isValidSeq_pos ha i
  have hv1 : 1 ≤ v := isValidSeq_pos hb j
  -- We have `u + v - 1 ≥ h`, so decrease `u` or `v` to hit `u' + v' = h + 1` with `u' ≤ u, v' ≤ v`!
  set u' := min u h
  set v' := h + 1 - u'
  have hu'1 : 1 ≤ u' := by dsimp only [u']; omega
  have hv'1 : 1 ≤ v' := by dsimp only [u', v']; omega
  have huv' : u' + v' = h + 1 := by dsimp only [u', v']; omega
  have hu'_le : u' ≤ u := min_le_left _ _
  have hv'_le : v' ≤ v := by dsimp only [u', v']; omega
  have hAu_ge : i.val + 1 ≤ countGe a u' := by
    rw [countGe_eq_card_fin]
    have hsub : Finset.univ.filter (fun r : Fin a.length => r.val ≤ i.val) ⊆
        Finset.univ.filter (fun r : Fin a.length => u' ≤ a[r]) := fun r hr =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hu'_le (isValidSeq_antitone ha (show r ≤ i from (Finset.mem_filter.mp hr).2))⟩
    have hcard : (Finset.univ.filter (fun r : Fin a.length => r.val ≤ i.val)).card = i.val + 1 := by
      have hbij : Finset.univ.filter (fun r : Fin a.length => r.val ≤ i.val) =
          (Finset.range (i.val + 1)).attach.image (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; have := i.isLt; omega⟩) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨fun h => ⟨r.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩,
               fun ⟨k, hk, hEq⟩ => by have h1 := Finset.mem_range.mp hk; have h2 : k = r.val := congrArg Fin.val hEq; omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
    exact hcard ▸ Finset.card_le_card hsub
  have hBv_ge : j.val + 1 ≤ countGe b v' := by
    rw [countGe_eq_card_fin]
    have hsub : Finset.univ.filter (fun r : Fin b.length => r.val ≤ j.val) ⊆
        Finset.univ.filter (fun r : Fin b.length => v' ≤ b[r]) := fun r hr =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hv'_le (isValidSeq_antitone hb (show r ≤ j from (Finset.mem_filter.mp hr).2))⟩
    have hcard : (Finset.univ.filter (fun r : Fin b.length => r.val ≤ j.val)).card = j.val + 1 := by
      have hbij : Finset.univ.filter (fun r : Fin b.length => r.val ≤ j.val) =
          (Finset.range (j.val + 1)).attach.image (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; have := j.isLt; omega⟩) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨fun h => ⟨r.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩,
               fun ⟨k, hk, hEq⟩ => by have h1 := Finset.mem_range.mp hk; have h2 : k = r.val := congrArg Fin.val hEq; omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
    exact hcard ▸ Finset.card_le_card hsub
  have hAu1 : 1 ≤ countGe a u' := by omega
  have hBv1 : 1 ≤ countGe b v' := by omega
  have hle_W := layerW_singleton_ge_of_countGe ha hb hAu1 hBv1
  have heq_h : u' + v' - 1 = h := by omega
  rw [heq_h] at hle_W
  refine ⟨u', v', hu'1, hv'1, huv', hAu1, hBv1, ?_⟩
  omega

/-- **CPW Corollaries**: From `cpw_of_arrows_lt_len`, clean linear upper bounds on `∑_{h=3}^D countGe b h`
(and `2 * countGe b 3` at `D = 3, 4`)! -/
lemma cpw_sum_ge3_le {N D : ℕ} (hD : 3 ≤ D) (G : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hnu : matchingNum G ≤ a.length + b.length - 2) :
    (∑ j : Fin b.length, ((b[j] - 1) - if Even b[j] then 1 else 0)) ≤
      a.length - 2 - (a.length - 1) / D := by
  obtain ⟨k', hk'1, hk'le, hcpw⟩ := cpw_of_arrows_lt_len hD G hdeg ha hb hArr hnu
  have hmono : k' - k' / D ≤ (a.length - 1) - (a.length - 1) / D := by
    have hq : k' / D ≤ (a.length - 1) / D := Nat.div_le_div_right hk'le
    have h1 := Nat.div_add_mod k' D
    have h2 := Nat.div_add_mod (a.length - 1) D
    have h3 := Nat.mod_lt k' (by omega : 0 < D)
    have h4 := Nat.mod_lt (a.length - 1) (by omega : 0 < D)
    by_cases h0 : (a.length - 1) / D = k' / D
    · omega
    · set qd := (a.length - 1) / D - k' / D
      have hqd : 1 ≤ qd := by omega
      have hmul : D * qd = D * ((a.length - 1) / D) - D * (k' / D) :=
        Nat.mul_sub_left_distrib D _ _
      have hstep : qd + (D - 1) ≤ D * qd := by
        have h1' : D * (qd - 1) + D = D * qd := by
          have h := Nat.mul_add D (qd - 1) 1
          rw [mul_one, Nat.sub_add_cancel hqd] at h
          exact h.symm
        have h2' : qd - 1 ≤ D * (qd - 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      omega
  have heven_eq : evenCountL b = ∑ j : Fin b.length, if Even b[j] then 1 else 0 := by
    unfold evenCountL; rw [Finset.card_filter]
  have hsum_split : ∑ j : Fin b.length, ((b[j] - 1) - if Even b[j] then 1 else 0) +
      ∑ j : Fin b.length, (if Even b[j] then 1 else 0) =
      ∑ j : Fin b.length, (b[j] - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hpos := isValidSeq_pos hb j
    split_ifs with hev
    · rcases hev with ⟨r, hr⟩; omega
    · omega
  have hmin_le : min ((k' + b.length - 1) / (k' + 1)) (1 + evenCountL b) ≤ 1 + evenCountL b := min_le_right _ _
  omega

set_option maxHeartbeats 800000 in
/-- **Zero-Boundary-Loss Matching Conservation Theorem (`edges_ge_matching_conservation`)**:
Let `G → (starForestL a, starForestL b)` with `2 ≤ a[0]`, `p := countGe a a[0]`, `t := b.length`,
`b1 := b[0]`, `S_b := ∑ j : Fin b.length, (b[j] - 1)`.
Given any vertex set `V_K ⊆ Fin N` (`G_rem := delIntEdges G V_K`, `e_del := G.edgeSet.ncard - G_rem.edgeSet.ncard`),
and any vertex set `X ⊆ Fin N` (`H := deleteVertsEdges G_rem X`, `r := X.card`, `e_X := G_rem.edgeSet.ncard - H.edgeSet.ncard`):
Let `r_R := min r (p - 1)`, `r_B := r - r_R`, and `I_out_lb := t - V_K.card / 2 - r_B`.
Then:
$$e_{\text{del}} + e_X + (2 t + S_b - V_K.\text{card} - (b_1 + 1) r_B) + (a_1 - 2) I_{\text{out\_lb}} + \min(p - 1 - r_R, I_{\text{out\_lb}}) \le e(G)!$$
(Setting `X = ∅` gives the direct `G_rem` bound with `r = r_R = r_B = 0`!) -/
theorem edges_ge_matching_conservation {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (ha2 : 2 ≤ a[0]'(isValidSeq_length_pos ha))
    (V_K X : Finset (Fin N)) :
    let a1 := a[0]'(isValidSeq_length_pos ha)
    let p := countGe a a1
    let t := b.length
    let b1 := b[0]'(isValidSeq_length_pos hb)
    let Sb := ∑ j : Fin b.length, (b[j] - 1)
    let G_rem := delIntEdges G V_K
    let H := deleteVertsEdges G_rem X
    let e_del := G.edgeSet.ncard - G_rem.edgeSet.ncard
    let e_X := G_rem.edgeSet.ncard - H.edgeSet.ncard
    let rR := min X.card (p - 1)
    let rB := X.card - rR
    let iOut := t - V_K.card / 2 - rB
    e_del + e_X + (2 * t + Sb - V_K.card - (b1 + 1) * rB) +
      (a1 - 2) * iOut + min (p - 1 - rR) iOut ≤ G.edgeSet.ncard := by
  intro a1 p t b1 Sb G_rem H e_del e_X rR rB iOut
  have hGrem_le : G_rem ≤ G := fun _ _ h => h.1
  have hH_le_Grem : H ≤ G_rem := fun _ _ h => h.1
  have hH_le_G : H ≤ G := le_trans hH_le_Grem hGrem_le
  have hnc_split : e_del + e_X + H.edgeSet.ncard = G.edgeSet.ncard := by
    have h1 : G_rem.edgeSet.ncard ≤ G.edgeSet.ncard :=
      Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hGrem_le) (Set.toFinite _)
    have h2 : H.edgeSet.ncard ≤ G_rem.edgeSet.ncard :=
      Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hH_le_Grem) (Set.toFinite _)
    omega
  -- It suffices to bound `H.edgeSet.ncard`!
  suffices hH_lb : (2 * t + Sb - V_K.card - (b1 + 1) * rB) +
      (a1 - 2) * iOut + min (p - 1 - rR) iOut ≤ H.edgeSet.ncard by omega
  -- Helper: greedily extract `m` edge-disjoint maximum matchings from `H`.
  have hex_match : ∀ m : ℕ, ∃ (M_tot : SimpleGraph (Fin N)) (sz : Fin m → ℕ),
      M_tot ≤ H ∧
      (∀ v : Fin N, M_tot.degree v ≤ m) ∧
      M_tot.edgeSet.ncard = ∑ i : Fin m, sz i ∧
      (∀ i : Fin m, matchingNum (H \ M_tot) ≤ sz i) := by
    intro m
    induction m with
    | zero =>
      exact ⟨⊥, Fin.elim0, bot_le, fun v => by simp, by simp, fun i => i.elim0⟩
    | succ m ih =>
      obtain ⟨M_prev, sz_prev, hMle, hMdeg, hMcard, hMmax⟩ := ih
      set H_cur := H \ M_prev
      obtain ⟨M_new, hMnew_le, hMnew_deg, hMnew_card⟩ := hasMatchingOfSize_matchingNum H_cur
      let M_tot := M_prev ⊔ M_new
      have hdisj : Disjoint M_prev.edgeSet M_new.edgeSet := by
        rw [Set.disjoint_left]; intro e h1 h2
        induction e using Sym2.ind with | _ u v => rw [mem_edgeSet] at h1 h2; exact (hMnew_le h2).2 h1
      have htot_le : M_tot ≤ H := sup_le hMle (le_trans hMnew_le sdiff_le)
      have htot_deg : ∀ v : Fin N, M_tot.degree v ≤ m + 1 := fun v => by
        have hsub : M_tot.neighborFinset v ⊆ M_prev.neighborFinset v ∪ M_new.neighborFinset v := fun w hw => by
          rw [Finset.mem_union, mem_neighborFinset, mem_neighborFinset]
          rw [mem_neighborFinset] at hw; exact hw
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le (M_prev.neighborFinset v) (M_new.neighborFinset v)
        have h3 := hMdeg v; have h4 := hMnew_deg v
        rw [M_tot.card_neighborFinset_eq_degree] at h1
        rw [M_prev.card_neighborFinset_eq_degree, M_new.card_neighborFinset_eq_degree] at h2
        omega
      have htot_card : M_tot.edgeSet.ncard = M_prev.edgeSet.ncard + M_new.edgeSet.ncard := by
        have hu : M_tot.edgeSet = M_prev.edgeSet ∪ M_new.edgeSet := by
          ext e; induction e using Sym2.ind with | _ u v => simp [M_tot]
        rw [hu, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
      have hdiff_le : H \ M_tot ≤ H_cur := fun u v h => ⟨h.1, fun hprev => h.2 (Or.inl hprev)⟩
      refine ⟨M_tot, Fin.snoc sz_prev (matchingNum H_cur), htot_le, fun v => by convert htot_deg v, ?_, ?_⟩
      · rw [htot_card, hMcard, hMnew_card, Fin.sum_univ_castSucc]; simp [Fin.snoc]
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [Fin.snoc_last]; exact matchingNum_mono hdiff_le
        · simp only [Fin.snoc_castSucc]
          exact le_trans (matchingNum_mono hdiff_le) (hMmax i')
  -- Extract `a1 - 1` maximum matchings `M_base`, and one more maximum matching `M_extra` of `H \ M_base`.
  obtain ⟨M_base, sz, hMbase_le, hMbase_deg, hMbase_card, hMbase_max⟩ := hex_match (a1 - 1)
  set H_rem1 := H \ M_base
  obtain ⟨M_extra, hMext_le, hMext_deg, hMext_card⟩ := hasMatchingOfSize_matchingNum H_rem1
  -- Trim `M_extra` to a submatching `M_trim ≤ M_extra` of size `min (matchingNum H_rem1) (p - 1 - rR)`!
  set k_trim := min (matchingNum H_rem1) (p - 1 - rR)
  have hMtrim_ex : ∃ M_trim : SimpleGraph (Fin N), M_trim ≤ M_extra ∧ M_trim.edgeSet.ncard = k_trim := by
    have hk_le : k_trim ≤ M_extra.edgeSet.ncard := by rw [hMext_card]; exact min_le_left _ _
    have hk_le' : k_trim ≤ M_extra.edgeFinset.card := by
      rwa [← Set.ncard_coe_finset, M_extra.coe_edgeFinset]
    obtain ⟨E', hE'sub, hE'card⟩ := Finset.exists_subset_card_eq hk_le'
    let M_trim : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (E' : Set (Sym2 (Fin N)))
    have hMtrim_le : M_trim ≤ M_extra := fun u v huv => by
      rcases huv with ⟨hmem, _⟩
      exact SimpleGraph.mem_edgeFinset.mp (hE'sub hmem)
    have hMtrim_es : M_trim.edgeSet = (E' : Set (Sym2 (Fin N))) := by
      ext e; induction e using Sym2.ind with | _ u v =>
      simp only [M_trim, mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe]
      exact ⟨fun h => h.1, fun h => ⟨h, M_extra.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hE'sub h))⟩⟩
    exact ⟨M_trim, hMtrim_le, by rw [hMtrim_es, Set.ncard_coe_finset, hE'card]⟩
  obtain ⟨M_trim, hMtrim_le, hMtrim_card⟩ := hMtrim_ex
  -- Split `X = X_R ⊔ X_B` with `X_R.card = rR`, `X_B.card = rB`.
  obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq (min_le_left X.card (p - 1))
  set X_B := X \ X_R
  have hXB_card : X_B.card = rB := by rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card]
  -- Define Red subgraph `R := (G_rem \ deleteVertsEdges G_rem X_R) ⊔ M_base ⊔ M_trim`!
  let R_X : SimpleGraph (Fin N) := G_rem \ deleteVertsEdges G_rem X_R
  let R : SimpleGraph (Fin N) := R_X ⊔ M_base ⊔ M_trim
  have hR_le_G : R ≤ G :=
    sup_le (sup_le (le_trans sdiff_le hGrem_le) (le_trans hMbase_le hH_le_G))
      (le_trans hMtrim_le (le_trans hMext_le (le_trans sdiff_le hH_le_G)))
  -- Prove `R` has NO copy of `starForestL a` (every `K_{1, a1}` in `R` hits `X_R` or an edge of `M_trim`, at most `rR + k_trim ≤ p - 1`!).
  have hno_red : ¬ (starForestL a).IsContained R := by
    rintro ⟨c⟩
    set I_top : Finset (Fin a.length) := Finset.univ.filter (fun i : Fin a.length => a1 ≤ a[i])
    have hItop_card : I_top.card = p := by rw [← countGe_eq_card_fin]
    -- Every `i ∈ I_top` has center `v_i = c ⟨i, 0⟩` with `R.degree v_i ≥ a1`.
    -- Since `M_base.degree v_i ≤ a1 - 1`, either `v_i ∈ X_R`, OR some leaf `c ⟨i, l⟩ ∈ X_R`,
    -- OR some edge `(v_i, c ⟨i, l⟩)` lies in `M_trim`!
    -- Since the stars `c ⟨i, _⟩` are vertex-disjoint, each `x ∈ X_R` hits at most 1 star,
    -- and each edge of `M_trim` hits at most 1 star (in fact its two endpoints would have to lie in the SAME star)!
    let hitsXR : Finset (Fin a.length) := I_top.filter (fun i => ∃ s : Fin (a[i] + 1), c ⟨i, s⟩ ∈ X_R)
    have hhitsXR_le : hitsXR.card ≤ rR := by
      -- Map each `i ∈ hitsXR` to a witness `x ∈ X_R` in its star; injective by `c.injective`!
      have hex : ∀ i ∈ hitsXR, ∃ x ∈ X_R, ∃ s : Fin (a[i] + 1), c ⟨i, s⟩ = x := fun i hi => by
        obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hi).2; exact ⟨c ⟨i, s⟩, hs, s, rfl⟩
      choose f hf_mem hf_wit using hex
      have hinj : Set.InjOn (fun i : hitsXR => f i.1 i.2) Set.univ := fun i₁ _ i₂ _ hEq => by
        obtain ⟨s₁, hs₁⟩ := hf_wit i₁.1 i₁.2
        obtain ⟨s₂, hs₂⟩ := hf_wit i₂.1 i₂.2
        have hce : c ⟨i₁.1, s₁⟩ = c ⟨i₂.1, s₂⟩ := hs₁.trans (hEq.trans hs₂.symm)
        exact Subtype.ext (Sigma.mk.inj (c.injective hce)).1
      have hsub : Finset.univ.image (fun i : hitsXR => f i.1 i.2) ⊆ X_R := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hf_mem i.1 i.2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun x y h => hinj (Set.mem_univ x) (Set.mem_univ y) h),
          Finset.card_univ, Fintype.card_coe, hXR_card] at hc
      exact hc
    let restI : Finset (Fin a.length) := I_top \ hitsXR
    have hrest_le : restI.card ≤ k_trim := by
      -- Every `i ∈ restI` has NO vertex in `X_R`, so none of its `a[i] ≥ a1` star edges are in `R_X`!
      -- Since `M_base.degree (c ⟨i, 0⟩) ≤ a1 - 1`, at least ONE star edge `s(c ⟨i, 0⟩, c ⟨i, l⟩)` must be in `M_trim`!
      have hex_e : ∀ i ∈ restI, ∃ e ∈ M_trim.edgeFinset, ∃ l : Fin a[i], e = s(c ⟨i, 0⟩, c ⟨i, ⟨l.val + 1, by omega⟩⟩) := by
        intro i hi
        have hi_top := (Finset.mem_sdiff.mp hi).1
        have hi_notX := (Finset.mem_sdiff.mp hi).2
        have hai_ge : a1 ≤ a[i] := (Finset.mem_filter.mp hi_top).2
        have hnoX : ∀ s : Fin (a[i] + 1), c ⟨i, s⟩ ∉ X_R := fun s hs =>
          hi_notX (Finset.mem_filter.mpr ⟨hi_top, ⟨s, hs⟩⟩)
        -- If all `a[i]` leaves were adjacent to `c ⟨i, 0⟩` in `M_base`, then `M_base.degree (c ⟨i, 0⟩) ≥ a1`, contradiction!
        by_contra hno
        push Not at hno
        let g : Fin a[i] → Fin N := fun l => c ⟨i, ⟨l.val + 1, by omega⟩⟩
        have hginj : Function.Injective g := fun l₁ l₂ h => by
          have h1 := c.injective h
          have h2 := eq_of_heq (Sigma.mk.inj h1).2
          exact Fin.ext (by have := congrArg Fin.val h2; dsimp only at this; omega)
        have hgsub : Finset.univ.image g ⊆ M_base.neighborFinset (c ⟨i, 0⟩) := by
          intro v hv; rcases Finset.mem_image.mp hv with ⟨l, _, rfl⟩
          rw [mem_neighborFinset]
          have hadjR : R.Adj (c ⟨i, 0⟩) (g l) :=
            c.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
          rcases hadjR with (hRX | hMb) | hMt
          · exfalso
            have h1 := hnoX 0; have h2 := hnoX ⟨l.val + 1, by omega⟩
            exact hRX.2 ⟨hRX.1, h1, h2⟩
          · exact hMb
          · exfalso
            exact hno s(c ⟨i, 0⟩, g l) (SimpleGraph.mem_edgeFinset.mpr hMt) l rfl
        have hcard := Finset.card_le_card hgsub
        rw [Finset.card_image_of_injective _ hginj, Finset.card_fin, SimpleGraph.card_neighborFinset_eq_degree] at hcard
        have := hMbase_deg (c ⟨i, 0⟩); omega
      choose fe hfe_mem hfe_wit using hex_e
      have hinj : Function.Injective (fun i : restI => fe i.1 i.2) := fun i₁ i₂ hEq => by
        obtain ⟨l₁, hl₁⟩ := hfe_wit i₁.1 i₁.2
        obtain ⟨l₂, hl₂⟩ := hfe_wit i₂.1 i₂.2
        have hs : s(c ⟨i₁.1, 0⟩, c ⟨i₁.1, ⟨l₁.val + 1, by omega⟩⟩) =
            s(c ⟨i₂.1, 0⟩, c ⟨i₂.1, ⟨l₂.val + 1, by omega⟩⟩) := hl₁.symm.trans (hEq.trans hl₂)
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Subtype.ext (Sigma.mk.inj (c.injective h1)).1
        · exact Subtype.ext (Sigma.mk.inj (c.injective h1)).1
      have hsub : Finset.univ.image (fun i : restI => fe i.1 i.2) ⊆ M_trim.edgeFinset := by
        intro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩; exact hfe_mem i.1 i.2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe] at hcard
      have htrim_eq : M_trim.edgeFinset.card = M_trim.edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, M_trim.coe_edgeFinset]
      omega
    have hsplit : restI.card + hitsXR.card = I_top.card := by
      have hle_sub : hitsXR ⊆ I_top := Finset.filter_subset _ _
      have := Finset.card_sdiff_of_subset hle_sub
      have := Finset.card_le_card hle_sub
      change (I_top \ hitsXR).card + hitsXR.card = I_top.card; omega
    have hp_pos : 1 ≤ p := by
      dsimp only [p]; rw [countGe_eq_card_fin]
      exact Finset.card_pos.mpr ⟨⟨0, isValidSeq_length_pos ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    have hk_le_p : k_trim ≤ p - 1 - rR := min_le_right _ _
    have hrR_le : rR ≤ p - 1 := min_le_right _ _
    omega
  -- Hence `G \ R` contains a copy `c` of `starForestL b`!
  rcases hArr R hR_le_G with hred | hblue
  · exact absurd hred hno_red
  obtain ⟨c⟩ := hblue
  -- Set `H_left := H \ (M_base ⊔ M_trim)`. Note every edge of `G \ R` lies in EITHER
  -- (1) `E(V_K)` (both endpoints in `V_K`), OR (2) incident to `X_B`, OR (3) `H_left`!
  let M_all : SimpleGraph (Fin N) := M_base ⊔ M_trim
  let H_left : SimpleGraph (Fin N) := H \ M_all
  have hMbase_trim_disj : Disjoint M_base.edgeSet M_trim.edgeSet := by
    rw [Set.disjoint_left]; intro e h1 h2
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet] at h1 h2; exact (hMext_le (hMtrim_le h2)).2 h1
  have hMall_le_H : M_all ≤ H := sup_le hMbase_le (le_trans hMtrim_le (le_trans hMext_le sdiff_le))
  have hH_decomp : H.edgeSet.ncard = M_base.edgeSet.ncard + M_trim.edgeSet.ncard + H_left.edgeSet.ncard := by
    have h1 : H.edgeSet = M_all.edgeSet ∪ H_left.edgeSet := by
      ext e; induction e using Sym2.ind with | _ u v =>
      simp only [H_left, Set.mem_union, mem_edgeSet, sdiff_adj]
      exact ⟨fun h => by by_cases hm : M_all.Adj u v; exact Or.inl hm; exact Or.inr ⟨h, hm⟩,
             fun h => h.elim (fun hm => hMall_le_H hm) (fun hl => hl.1)⟩
    have hd1 : Disjoint M_all.edgeSet H_left.edgeSet := by
      rw [Set.disjoint_left]; intro e h1 h2
      induction e using Sym2.ind with | _ u v => rw [mem_edgeSet] at h1 h2; exact h2.2 h1
    have h2 : M_all.edgeSet = M_base.edgeSet ∪ M_trim.edgeSet := by
      ext e; induction e using Sym2.ind with | _ u v => simp [M_all]
    rw [h1, Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _),
        h2, Set.ncard_union_eq hMbase_trim_disj (Set.toFinite _) (Set.toFinite _)]
  -- Partition stars `j : Fin b.length` of `c`:
  -- `I_X`: stars touching `X_B`; `I_in`: stars not touching `X_B` with NO edge in `H_left`; `I_out`: rest!
  let starEdge (j : Fin b.length) (l : Fin b[j]) : Sym2 (Fin N) := s(c ⟨j, 0⟩, c ⟨j, ⟨l.val + 1, by omega⟩⟩)
  have hstar_in_B : ∀ (j : Fin b.length) (l : Fin b[j]), (G \ R).Adj (c ⟨j, 0⟩) (c ⟨j, ⟨l.val + 1, by omega⟩⟩) :=
    fun j l => c.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
  -- Key edge classification: every edge of `G \ R` with neither endpoint in `X_B` is either in `V_K × V_K` or in `H_left`!
  have hedge_class : ∀ {u v : Fin N}, (G \ R).Adj u v → u ∉ X_B → v ∉ X_B →
      (u ∈ V_K ∧ v ∈ V_K) ∨ H_left.Adj u v := fun {u v} huv huXB hvXB => by
    by_cases hVK : u ∈ V_K ∧ v ∈ V_K
    · exact Or.inl hVK
    · right
      have hGrem_uv : G_rem.Adj u v := ⟨huv.1, fun h => hVK ⟨h.1, h.2.1⟩⟩
      have huXR : u ∉ X_R := fun hu => huv.2 (Or.inl (Or.inl ⟨hGrem_uv, fun h => h.2.1 hu⟩))
      have hvXR : v ∉ X_R := fun hv => huv.2 (Or.inl (Or.inl ⟨hGrem_uv, fun h => h.2.2 hv⟩))
      have huX : u ∉ X := fun h => huXB (Finset.mem_sdiff.mpr ⟨h, huXR⟩)
      have hvX : v ∉ X := fun h => hvXB (Finset.mem_sdiff.mpr ⟨h, hvXR⟩)
      have hH_uv : H.Adj u v := ⟨hGrem_uv, huX, hvX⟩
      refine ⟨hH_uv, fun hm => huv.2 ?_⟩
      rcases hm with hmb | hmt
      · exact Or.inl (Or.inr hmb)
      · exact Or.inr hmt
  let I_X : Finset (Fin b.length) := Finset.univ.filter (fun j => ∃ s : Fin (b[j] + 1), c ⟨j, s⟩ ∈ X_B)
  let I_out : Finset (Fin b.length) := (Finset.univ \ I_X).filter
    (fun j => ∃ l : Fin b[j], H_left.Adj (c ⟨j, 0⟩) (c ⟨j, ⟨l.val + 1, by omega⟩⟩))
  let I_in : Finset (Fin b.length) := (Finset.univ \ I_X) \ I_out
  -- Bound 1: `I_X.card ≤ rB`
  have hIX_le : I_X.card ≤ rB := by
    have hex : ∀ j ∈ I_X, ∃ x ∈ X_B, ∃ s : Fin (b[j] + 1), c ⟨j, s⟩ = x := fun j hj => by
      obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hj).2; exact ⟨c ⟨j, s⟩, hs, s, rfl⟩
    choose f hf_mem hf_wit using hex
    have hinj : Function.Injective (fun j : I_X => f j.1 j.2) := fun j₁ j₂ hEq => by
      obtain ⟨s₁, hs₁⟩ := hf_wit j₁.1 j₁.2
      obtain ⟨s₂, hs₂⟩ := hf_wit j₂.1 j₂.2
      exact Subtype.ext (Sigma.mk.inj (c.injective (hs₁.trans (hEq.trans hs₂.symm)))).1
    have hsub : Finset.univ.image (fun j : I_X => f j.1 j.2) ⊆ X_B := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hf_mem j.1 j.2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hXB_card] at hc
    exact hc
  -- Bound 2: `I_out.card ≤ matchingNum H_left` (1 edge per star in `I_out` forms a matching in `H_left`!)
  have hIout_le_nu : I_out.card ≤ matchingNum H_left := by
    have hex : ∀ j ∈ I_out, ∃ l : Fin b[j], H_left.Adj (c ⟨j, 0⟩) (c ⟨j, ⟨l.val + 1, by omega⟩⟩) := fun j hj =>
      (Finset.mem_filter.mp hj).2
    choose fl hfl using hex
    let E_out : Finset (Sym2 (Fin N)) := I_out.attach.image (fun j => starEdge j.1 (fl j.1 j.2))
    let M_out : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (E_out : Set (Sym2 (Fin N)))
    have hEout_inj : Function.Injective (fun j : I_out => starEdge j.1 (fl j.1 j.2)) := fun j₁ j₂ h => by
      simp only [starEdge, Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Subtype.ext (Sigma.mk.inj (c.injective h1)).1
      · exact Subtype.ext (Sigma.mk.inj (c.injective h1)).1
    have hMout_le : M_out ≤ H_left := fun u v huv => by
      rcases huv with ⟨hmem, _⟩
      rcases Finset.mem_image.mp hmem with ⟨j, _, hjEq⟩
      rw [Sym2.eq_iff] at hjEq
      rcases hjEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hfl j.1 j.2
      · exact (hfl j.1 j.2).symm
    have hMout_deg : ∀ [DecidableRel M_out.Adj] (v : Fin N), M_out.degree v ≤ 1 := by
      intro _ v
      rw [← M_out.card_neighborFinset_eq_degree]
      refine Finset.card_le_one.mpr (fun w₁ hw₁ w₂ hw₂ => ?_)
      rw [mem_neighborFinset] at hw₁ hw₂
      rcases Finset.mem_image.mp hw₁.1 with ⟨j₁, _, hj₁⟩
      rcases Finset.mem_image.mp hw₂.1 with ⟨j₂, _, hj₂⟩
      have hj_eq : j₁ = j₂ := by
        rw [Sym2.eq_iff] at hj₁ hj₂
        rcases hj₁ with ⟨hv1, _⟩ | ⟨_, hv1⟩ <;> rcases hj₂ with ⟨hv2, _⟩ | ⟨_, hv2⟩ <;>
          exact Subtype.ext (Sigma.mk.inj (c.injective (hv1.trans hv2.symm))).1
      subst hj_eq
      rw [Sym2.eq_iff] at hj₁ hj₂
      have hne0 : c ⟨j₁.1, 0⟩ ≠ c ⟨j₁.1, ⟨(fl j₁.1 j₁.2).val + 1, by have := (fl j₁.1 j₁.2).isLt; omega⟩⟩ := fun h => by
        have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (c.injective h)).2)
        simp only [Fin.val_zero] at this; omega
      rcases hj₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact h2.symm.trans h4
      · exact absurd (h1.trans h4.symm) hne0
      · exact absurd (h3.trans h2.symm) hne0
      · exact h1.symm.trans h3
    have hMout_es : M_out.edgeSet = (E_out : Set (Sym2 (Fin N))) := by
      ext e; induction e using Sym2.ind with | _ u v =>
      simp only [M_out, mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe]
      exact ⟨fun h => h.1, fun h => ⟨h, H_left.ne_of_adj (hMout_le ⟨h, by
        rcases Finset.mem_image.mp h with ⟨j, _, hj⟩; rw [Sym2.eq_iff] at hj
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact H_left.ne_of_adj (hfl j.1 j.2)
        · exact (H_left.ne_of_adj (hfl j.1 j.2)).symm⟩)⟩⟩
    have hMout_card : M_out.edgeSet.ncard = I_out.card := by
      rw [hMout_es, Set.ncard_coe_finset]
      dsimp only [E_out]
      rw [Finset.card_image_of_injective _ hEout_inj, Finset.card_attach]
    exact le_matchingNum_of_hasMatchingOfSize ⟨M_out, hMout_le, hMout_deg, hMout_card⟩
  -- Bound 3: `|M_base| ≥ (a1 - 1) * I_out.card` AND `|M_trim| ≥ min (p - 1 - rR) I_out.card`!
  have hHleft_le_Hrem1 : H_left ≤ H_rem1 := fun u v h => ⟨h.1, fun hmb => h.2 (Or.inl hmb)⟩
  have hIout_le_rem1 : I_out.card ≤ matchingNum H_rem1 :=
    le_trans hIout_le_nu (matchingNum_mono hHleft_le_Hrem1)
  have hMbase_ge : (a1 - 1) * I_out.card ≤ M_base.edgeSet.ncard := by
    rw [hMbase_card]
    calc (a1 - 1) * I_out.card = ∑ _i : Fin (a1 - 1), I_out.card := by simp
      _ ≤ ∑ i : Fin (a1 - 1), sz i := Finset.sum_le_sum (fun i _ => le_trans hIout_le_rem1 (hMbase_max i))
  have hMtrim_ge : min (p - 1 - rR) I_out.card ≤ M_trim.edgeSet.ncard := by
    rw [hMtrim_card]; dsimp only [k_trim]
    exact le_min (le_trans (min_le_right _ _) hIout_le_rem1) (min_le_left _ _)
  -- Bound 4: Count `e_in` (edges in `V_K × V_K`) and `e_out` (edges in `H_left`) per star `j ∈ Fin b.length \ I_X`!
  let d_in (j : Fin b.length) : ℕ :=
    (Finset.univ.filter (fun l : Fin b[j] => c ⟨j, 0⟩ ∈ V_K ∧ c ⟨j, ⟨l.val + 1, by omega⟩⟩ ∈ V_K)).card
  let d_out (j : Fin b.length) : ℕ :=
    (Finset.univ.filter (fun l : Fin b[j] => H_left.Adj (c ⟨j, 0⟩) (c ⟨j, ⟨l.val + 1, by omega⟩⟩))).card
  -- Every star `j ∉ I_X` has `d_in j + d_out j ≥ b[j]`!
  have hd_sum : ∀ j ∈ Finset.univ \ I_X, b[j] ≤ d_in j + d_out j := fun j hj => by
    have hnotX : ∀ s : Fin (b[j] + 1), c ⟨j, s⟩ ∉ X_B := fun s hs =>
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, hs⟩⟩)
    have hcov : (Finset.univ : Finset (Fin b[j])) ⊆
        Finset.univ.filter (fun l : Fin b[j] => c ⟨j, 0⟩ ∈ V_K ∧ c ⟨j, ⟨l.val + 1, by omega⟩⟩ ∈ V_K) ∪
        Finset.univ.filter (fun l : Fin b[j] => H_left.Adj (c ⟨j, 0⟩) (c ⟨j, ⟨l.val + 1, by omega⟩⟩)) := fun l _ => by
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hedge_class (hstar_in_B j l) (hnotX 0) (hnotX ⟨l.val + 1, by omega⟩) with h1 | h2
      · exact Or.inl ⟨Finset.mem_univ _, h1⟩
      · exact Or.inr ⟨Finset.mem_univ _, h2⟩
    have hc := Finset.card_le_card hcov
    rw [Finset.card_fin] at hc
    exact le_trans hc (Finset.card_union_le _ _)
  -- Every `j ∈ I_in` has `d_out j = 0`, so `b[j] ≤ d_in j`, and ALL `b[j] + 1` vertices of star `j` lie in `V_K`!
  -- Every `j ∈ I_out` uses at least `d_in j` vertices in `V_K` (namely the `d_in j` leaves in `V_K`!).
  -- Hence `I_in.card + ∑ j ∈ Finset.univ \ I_X, d_in j ≤ V_K.card` AND `2 * I_in.card ≤ V_K.card`!
  have hVK_pack : I_in.card + ∑ j ∈ Finset.univ \ I_X, d_in j ≤ V_K.card ∧ 2 * I_in.card ≤ V_K.card := by
    let V_star (j : Fin b.length) : Finset (Fin N) :=
      (Finset.univ : Finset (Fin (b[j] + 1))).image (fun s => c ⟨j, s⟩) ∩ V_K
    have hdisj : Set.PairwiseDisjoint ((Finset.univ \ I_X : Finset (Fin b.length)) : Set (Fin b.length)) V_star := by
      intro j₁ _ j₂ _ hne
      show Disjoint (V_star j₁) (V_star j₂)
      rw [Finset.disjoint_left]; intro v hv₁ hv₂
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hv₁).1 with ⟨s₁, _, hs₁⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hv₂).1 with ⟨s₂, _, hs₂⟩
      exact hne (Sigma.mk.inj (c.injective (hs₁.trans hs₂.symm))).1
    have hbi_sub : (Finset.univ \ I_X).biUnion V_star ⊆ V_K := by
      intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩; exact (Finset.mem_inter.mp hvj).2
    have hsum_le : ∑ j ∈ Finset.univ \ I_X, (V_star j).card ≤ V_K.card := by
      rw [← Finset.card_biUnion hdisj]; exact Finset.card_le_card hbi_sub
    have hVstar_ge_din : ∀ j ∈ Finset.univ \ I_X, d_in j ≤ (V_star j).card := fun j _ => by
      let L_in := Finset.univ.filter (fun l : Fin b[j] => c ⟨j, 0⟩ ∈ V_K ∧ c ⟨j, ⟨l.val + 1, by omega⟩⟩ ∈ V_K)
      let g : Fin b[j] → Fin N := fun l => c ⟨j, ⟨l.val + 1, by omega⟩⟩
      have hinj : Function.Injective g := fun l₁ l₂ h => by
        have h2 := eq_of_heq (Sigma.mk.inj (c.injective h)).2
        exact Fin.ext (by have := congrArg Fin.val h2; dsimp only at this; omega)
      have hsub : L_in.image g ⊆ V_star j := fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨⟨l.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩,
          (Finset.mem_filter.mp hl).2.2⟩
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hinj] at hc
    have hVstar_ge_in : ∀ j ∈ I_in, d_in j + 1 ≤ (V_star j).card ∧ 2 ≤ (V_star j).card := fun j hj => by
      have hj_nX := (Finset.mem_sdiff.mp hj).1
      have hj_nO := (Finset.mem_sdiff.mp hj).2
      have hdout0 : d_out j = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro l _ hadj; exact hj_nO (Finset.mem_filter.mpr ⟨hj_nX, ⟨l, hadj⟩⟩)
      have hbj_pos : 1 ≤ b[j] := isValidSeq_pos hb j
      have hdin_pos : 1 ≤ d_in j := by have := hd_sum j hj_nX; omega
      obtain ⟨l0, hl0⟩ := Finset.card_pos.mp hdin_pos
      have hc0_VK : c ⟨j, 0⟩ ∈ V_K := (Finset.mem_filter.mp hl0).2.1
      let L_in := Finset.univ.filter (fun l : Fin b[j] => c ⟨j, 0⟩ ∈ V_K ∧ c ⟨j, ⟨l.val + 1, by omega⟩⟩ ∈ V_K)
      let g : Fin b[j] → Fin N := fun l => c ⟨j, ⟨l.val + 1, by omega⟩⟩
      have hinj : Function.Injective g := fun l₁ l₂ h => by
        have h2 := eq_of_heq (Sigma.mk.inj (c.injective h)).2
        exact Fin.ext (by have := congrArg Fin.val h2; dsimp only at this; omega)
      have hnotmem : c ⟨j, 0⟩ ∉ L_in.image g := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨l, _, hl⟩
        have h2 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (c.injective hl)).2)
        simp only [Fin.val_zero] at h2; omega
      have hsub : insert (c ⟨j, 0⟩) (L_in.image g) ⊆ V_star j := Finset.insert_subset
        (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0_VK⟩)
        (fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨⟨l.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩,
            (Finset.mem_filter.mp hl).2.2⟩)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hinj] at hc
      change d_in j + 1 ≤ (V_star j).card at hc
      exact ⟨hc, by omega⟩
    constructor
    · have hpart : Finset.univ \ I_X = I_in ∪ I_out :=
        (Finset.sdiff_union_of_subset (Finset.filter_subset _ _)).symm
      have hdisj_io : Disjoint I_in I_out := Finset.sdiff_disjoint
      rw [hpart, Finset.sum_union hdisj_io] at hsum_le ⊢
      have h1 : I_in.card + ∑ j ∈ I_in, d_in j ≤ ∑ j ∈ I_in, (V_star j).card := by
        calc I_in.card + ∑ j ∈ I_in, d_in j = ∑ j ∈ I_in, (d_in j + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, add_comm]
          _ ≤ ∑ j ∈ I_in, (V_star j).card := Finset.sum_le_sum (fun j hj => (hVstar_ge_in j hj).1)
      have h2 : ∑ j ∈ I_out, d_in j ≤ ∑ j ∈ I_out, (V_star j).card :=
        Finset.sum_le_sum (fun j hj => hVstar_ge_din j (Finset.mem_filter.mp hj).1)
      omega
    · have hsub_in : I_in ⊆ Finset.univ \ I_X := Finset.sdiff_subset
      calc 2 * I_in.card = ∑ _j ∈ I_in, 2 := by simp [mul_comm]
        _ ≤ ∑ j ∈ I_in, (V_star j).card := Finset.sum_le_sum (fun j hj => (hVstar_ge_in j hj).2)
        _ ≤ ∑ j ∈ Finset.univ \ I_X, (V_star j).card := Finset.sum_le_sum_of_subset hsub_in
        _ ≤ V_K.card := hsum_le
  -- Bound 5: `∑ j ∈ Finset.univ \ I_X, d_out j ≤ H_left.edgeSet.ncard` (edges of distinct stars are distinct!)
  have heout_le : ∑ j ∈ Finset.univ \ I_X, d_out j ≤ H_left.edgeSet.ncard := by
    let E_j (j : Fin b.length) : Finset (Sym2 (Fin N)) :=
      (Finset.univ.filter (fun l : Fin b[j] => H_left.Adj (c ⟨j, 0⟩) (c ⟨j, ⟨l.val + 1, by omega⟩⟩))).image (starEdge j)
    have hEj_card : ∀ j, (E_j j).card = d_out j := fun j => by
      dsimp only [E_j, d_out]
      refine Finset.card_image_of_injective _ (fun l₁ l₂ h => ?_)
      simp only [starEdge, Sym2.eq_iff] at h
      have hne0 : ∀ l : Fin b[j], c ⟨j, 0⟩ ≠ c ⟨j, ⟨l.val + 1, by have := l.isLt; omega⟩⟩ := fun l heq => by
        have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
        simp only [Fin.val_zero] at this; omega
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (c.injective h2)).2); dsimp only at this; exact Fin.ext (by omega)
      · exact absurd h1 (hne0 l₂)
    have hdisj_E : Set.PairwiseDisjoint ((Finset.univ \ I_X : Finset (Fin b.length)) : Set (Fin b.length)) E_j := by
      intro j₁ _ j₂ _ hne
      show Disjoint (E_j j₁) (E_j j₂)
      rw [Finset.disjoint_left]; intro e he₁ he₂
      rcases Finset.mem_image.mp he₁ with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨l₂, _, hEq⟩
      simp only [starEdge, Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne (Sigma.mk.inj (c.injective h1)).1.symm
      · exact hne (Sigma.mk.inj (c.injective h1)).1.symm
    have hsub_E : (Finset.univ \ I_X).biUnion E_j ⊆ H_left.edgeFinset := by
      intro e he; rcases Finset.mem_biUnion.mp he with ⟨j, _, hej⟩
      rcases Finset.mem_image.mp hej with ⟨l, hl, rfl⟩
      exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hl).2
    have hc := Finset.card_le_card hsub_E
    rw [Finset.card_biUnion hdisj_E, ← Set.ncard_coe_finset, H_left.coe_edgeFinset] at hc
    calc ∑ j ∈ Finset.univ \ I_X, d_out j = ∑ j ∈ Finset.univ \ I_X, (E_j j).card :=
          Finset.sum_congr rfl (fun j _ => (hEj_card j).symm)
      _ ≤ H_left.edgeSet.ncard := hc
  -- Final 5-line arithmetic combination!
  have hpart_all : I_X.card + I_in.card + I_out.card = t := by
    have h1 : I_in.card + I_out.card = (Finset.univ \ I_X).card := by
      have hsub : I_out ⊆ Finset.univ \ I_X := Finset.filter_subset _ _
      have := Finset.card_le_card hsub
      change ((Finset.univ \ I_X) \ I_out).card + I_out.card = (Finset.univ \ I_X).card
      rw [Finset.card_sdiff_of_subset hsub]; omega
    have h2 : (Finset.univ \ I_X).card + I_X.card = t := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I_X), Finset.card_univ, Fintype.card_fin]
      have : I_X.card ≤ t := by
        calc I_X.card ≤ (Finset.univ : Finset (Fin b.length)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = t := Fintype.card_fin _
      omega
    omega
  have hsum_b : ∑ j : Fin b.length, b[j] = t + Sb := by
    dsimp only [t, Sb]
    calc ∑ j : Fin b.length, b[j] = ∑ j : Fin b.length, (1 + (b[j] - 1)) :=
          Finset.sum_congr rfl (fun j _ => by have := isValidSeq_pos hb j; omega)
      _ = ∑ _j : Fin b.length, 1 + ∑ j : Fin b.length, (b[j] - 1) := Finset.sum_add_distrib
      _ = b.length + ∑ j : Fin b.length, (b[j] - 1) := by simp
  have hsum_IX : ∑ j ∈ I_X, b[j] ≤ b1 * I_X.card := by
    calc ∑ j ∈ I_X, b[j] ≤ ∑ _j ∈ I_X, b1 := Finset.sum_le_sum (fun j _ => by
          have := isValidSeq_antitone hb (show (⟨0, isValidSeq_length_pos hb⟩ : Fin b.length) ≤ j from Nat.zero_le _)
          simpa [b1] using this)
      _ = b1 * I_X.card := by simp [mul_comm]
  have hsum_nX : ∑ j ∈ Finset.univ \ I_X, b[j] + ∑ j ∈ I_X, b[j] = t + Sb := by
    rw [← hsum_b, Finset.sum_sdiff (Finset.subset_univ I_X)]
  have hsum_din_dout : ∑ j ∈ Finset.univ \ I_X, b[j] ≤
      ∑ j ∈ Finset.univ \ I_X, d_in j + ∑ j ∈ Finset.univ \ I_X, d_out j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hd_sum
  have hiOut_le_Iout : iOut ≤ I_out.card := by
    dsimp only [iOut]; omega
  have h2t_bound : 2 * t + Sb - V_K.card - (b1 + 1) * rB ≤ I_out.card + H_left.edgeSet.ncard := by
    have hmul : b1 * I_X.card ≤ b1 * rB := Nat.mul_le_mul_left b1 hIX_le
    have hbr : (b1 + 1) * rB = b1 * rB + rB := by ring
    omega
  have ha1_mul : (a1 - 2) * iOut + I_out.card ≤ (a1 - 1) * I_out.card := by
    have h1 : (a1 - 2) * iOut ≤ (a1 - 2) * I_out.card := Nat.mul_le_mul_left _ hiOut_le_Iout
    have h2 : (a1 - 2) * I_out.card + I_out.card = (a1 - 1) * I_out.card := by
      have : a1 - 1 = (a1 - 2) + 1 := by omega
      rw [this, add_mul, one_mul]
    omega
  have hmin_mono : min (p - 1 - rR) iOut ≤ min (p - 1 - rR) I_out.card := min_le_min le_rfl hiOut_le_Iout
  rw [hH_decomp]
  omega

end Step3Foundations

end Erdos561
