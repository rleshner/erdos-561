module

public import Erdos561.Engine.IteratedLovasz

public section

open SimpleGraph Finset
open scoped Classical

namespace Erdos561

/-- **Universal `tauAB` Upper Bound via Boundary Vertices of `Ks`**:
For ANY pairwise disjoint `LovaszComp G D α β K` list `Ks` with `HasABColoring (delIntEdgesList G Ks) α β`,
deleting one vertex from each `b = 0` component and all boundary vertices (at most `b_K`) from each
`b ≥ 1` component yields an `(α, β)`-colorable graph, hence:
`tauAB G α β ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum`! -/
theorem tauAB_le_sum_max_one_bdry {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (hrem_col : HasABColoring (delIntEdgesList G Ks) α β) :
    tauAB G α β ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum := by
  set G_rem := delIntEdgesList G Ks
  have hGrem_deg : ∀ K ∈ Ks, ∀ v ∈ K, G_rem.degree v = D - degIn G K v := by
    intro K hK v hv
    rw [degree_delIntEdgesList_of_mem G hdisj hK hv, (hcomp K hK).hdeg_G v hv]
  -- For each `K ∈ Ks`, pick `U_K ⊆ K` of size `≤ max 1 (bdryDef G D K)` covering all boundary vertices
  -- and leaving `deleteVertsEdges (inducedOn G K) U_K` `(α, β)`-colorable!
  have hex_UK : ∀ K : {K // K ∈ Ks}, ∃ U_K : Finset (Fin N),
      U_K ⊆ K.1 ∧ U_K.card ≤ max 1 (bdryDef G D K.1) ∧
      (∀ v ∈ K.1, 1 ≤ G_rem.degree v → v ∈ U_K) ∧
      HasABColoring (deleteVertsEdges (inducedOn G K.1) U_K) α β := by
    rintro ⟨K, hK⟩
    have hKc := hcomp K hK
    by_cases hb0 : bdryDef G D K = 0
    · obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [lovaszComp_card_eq hKc]; omega : 0 < K.card)
      refine ⟨{v₀}, Finset.singleton_subset_iff.mpr hv₀, by simp, fun v hv hpos => ?_, hKc.hcol_b0 hb0 v₀ hv₀⟩
      have hdv := hGrem_deg K hK v hv
      have hle : D - degIn G K v ≤ bdryDef G D K :=
        Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hv
      omega
    · let U_K := K.filter (fun v => 1 ≤ G_rem.degree v)
      have hUK_card : U_K.card ≤ bdryDef G D K := by
        calc U_K.card = ∑ _v ∈ U_K, 1 := by simp
          _ ≤ ∑ v ∈ U_K, G_rem.degree v := Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
          _ ≤ ∑ v ∈ K, G_rem.degree v := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = bdryDef G D K := Finset.sum_congr rfl (fun v hv => hGrem_deg K hK v hv)
      refine ⟨U_K, Finset.filter_subset _ _, le_trans hUK_card (le_max_right _ _),
        fun v hv hpos => Finset.mem_filter.mpr ⟨hv, hpos⟩,
        hasABColoring_mono (deleteVertsEdges_le _ _) (hKc.hcol_bpos (by omega))⟩
  choose fU hfU_sub hfU_card hfU_bdry hfU_col using hex_UK
  let U : Finset (Fin N) := Ks.toFinset.attach.biUnion (fun K => fU ⟨K.1, List.mem_toFinset.mp K.2⟩)
  have hU_card : U.card ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum := by
    have haux : ∀ (L : List (Finset (Fin N))) (hL : ∀ K ∈ L, K ∈ Ks),
        (L.toFinset.attach.biUnion (fun K => fU ⟨K.1, hL K.1 (List.mem_toFinset.mp K.2)⟩)).card ≤
          (L.map (fun K => max 1 (bdryDef G D K))).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons K L' ihL =>
        intro hL
        have hsub : ((K :: L').toFinset.attach.biUnion (fun C => fU ⟨C.1, hL C.1 (List.mem_toFinset.mp C.2)⟩)) ⊆
            fU ⟨K, hL K (List.mem_cons_self ..)⟩ ∪
              (L'.toFinset.attach.biUnion (fun C => fU ⟨C.1, hL C.1 (List.mem_cons_of_mem _ (List.mem_toFinset.mp C.2))⟩)) := by
          intro v hv
          rcases Finset.mem_biUnion.mp hv with ⟨⟨C, hC⟩, _, hvU⟩
          rw [List.mem_toFinset] at hC
          rcases List.mem_cons.mp hC with rfl | hCL'
          · exact Finset.mem_union_left _ hvU
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨C, List.mem_toFinset.mpr hCL'⟩, Finset.mem_attach _ _, hvU⟩)
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have hcK : (fU ⟨K, hL K (List.mem_cons_self ..)⟩).card ≤ max 1 (bdryDef G D K) :=
          hfU_card ⟨K, hL K (List.mem_cons_self ..)⟩
        have hih := ihL (fun C hC => hL C (List.mem_cons_of_mem _ hC))
        rw [List.map_cons, List.sum_cons]; omega
    exact haux Ks (fun _ h => h)
  -- Build an `(α, β)`-coloring of `G' := deleteVertsEdges G U`!
  obtain ⟨R_rem, hRrem_le, hRrem_deg, hBrem_deg⟩ := hrem_col
  have hex_RK : ∀ K : {K // K ∈ Ks}, ∃ R_K : SimpleGraph (Fin N),
      R_K ≤ deleteVertsEdges (inducedOn G K.1) (fU K) ∧
      (∀ v : Fin N, R_K.degree v ≤ α) ∧
      (∀ v : Fin N, (deleteVertsEdges (inducedOn G K.1) (fU K) \ R_K).degree v ≤ β) := fun K => by
    obtain ⟨R_K, h1, h2, h3⟩ := hfU_col K
    exact ⟨R_K, h1, fun v => h2 v, fun v => h3 v⟩
  choose fR hfR_le hfR_deg hfB_deg using hex_RK
  set G' := deleteVertsEdges G U
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G'.Adj x y ∧
        ((G_rem.Adj x y ∧ R_rem.Adj x y) ∨
          (∃ (K : {K // K ∈ Ks}), (fR K).Adj x y))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.imp (fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩)
        (fun ⟨K, hK⟩ => ⟨K, hK.symm⟩)⟩⟩
      loopless := ⟨fun x ⟨h1, _⟩ => G'.loopless.irrefl x h1⟩ }
  have hRle : R ≤ G' := fun _ _ h => h.1
  have hpw_disj : ∀ K₁ ∈ Ks, ∀ K₂ ∈ Ks, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
    exact fun _ h₁ _ h₂ hne => hdisj.forall h₁ h₂ hne
  have hno_Grem_in_K : ∀ K ∈ Ks, ∀ v ∈ K, v ∉ U → ∀ w : Fin N, ¬ G_rem.Adj v w := by
    intro K hK v hv hvU w hadj
    have hpos : 1 ≤ G_rem.degree v := by
      rw [← G_rem.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hadj⟩
    have hvUK : v ∈ fU ⟨K, hK⟩ := hfU_bdry ⟨K, hK⟩ v hv hpos
    exact hvU (Finset.mem_biUnion.mpr ⟨⟨K, List.mem_toFinset.mpr hK⟩, Finset.mem_attach _ _, hvUK⟩)
  have hcol : HasABColoring G' α β := by
    refine ⟨R, hRle, fun v => ?_, fun v => ?_⟩
    · by_cases hvU : v ∈ U
      · have h0 : R.degree v = 0 := by
          rw [← R.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; exact ((mem_neighborFinset _ _ _).mp hw).1.2.1 hvU
        omega
      · by_cases hvK : ∃ K ∈ Ks, v ∈ K
        · obtain ⟨K, hK, hvK⟩ := hvK
          have hsub : R.neighborFinset v ⊆ (fR ⟨K, hK⟩).neighborFinset v := fun w hw => by
            rw [mem_neighborFinset] at hw ⊢
            rcases hw.2 with ⟨hrem, _⟩ | ⟨K', hRK'⟩
            · exact absurd hrem (hno_Grem_in_K K hK v hvK hvU w)
            · have hvK' : v ∈ K'.1 := (hfR_le K' hRK').1.1
              have hEq : K' = ⟨K, hK⟩ := Subtype.ext (by
                by_contra hne; exact Finset.disjoint_left.mp (hpw_disj K hK K'.1 K'.2 (Ne.symm hne)) hvK hvK')
              rw [← hEq]; exact hRK'
          calc R.degree v = (R.neighborFinset v).card := (R.card_neighborFinset_eq_degree v).symm
            _ ≤ ((fR ⟨K, hK⟩).neighborFinset v).card := Finset.card_le_card hsub
            _ = (fR ⟨K, hK⟩).degree v := (fR ⟨K, hK⟩).card_neighborFinset_eq_degree v
            _ ≤ α := hfR_deg ⟨K, hK⟩ v
        · push Not at hvK
          have hsub : R.neighborFinset v ⊆ R_rem.neighborFinset v := fun w hw => by
            rw [mem_neighborFinset] at hw ⊢
            rcases hw.2 with ⟨_, hRr⟩ | ⟨K', hRK'⟩
            · exact hRr
            · exact absurd (hfR_le K' hRK').1.1 (hvK K'.1 K'.2)
          calc R.degree v = (R.neighborFinset v).card := (R.card_neighborFinset_eq_degree v).symm
            _ ≤ (R_rem.neighborFinset v).card := Finset.card_le_card hsub
            _ = R_rem.degree v := R_rem.card_neighborFinset_eq_degree v
            _ ≤ α := hRrem_deg v
    · by_cases hvU : v ∈ U
      · have h0 : (G' \ R).degree v = 0 := by
          rw [← (G' \ R).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; exact ((mem_neighborFinset _ _ _).mp hw).1.2.1 hvU
        omega
      · by_cases hvK : ∃ K ∈ Ks, v ∈ K
        · obtain ⟨K, hK, hvK⟩ := hvK
          have hsub : (G' \ R).neighborFinset v ⊆ (deleteVertsEdges (inducedOn G K) (fU ⟨K, hK⟩) \ fR ⟨K, hK⟩).neighborFinset v := fun w hw => by
            rw [mem_neighborFinset] at hw ⊢
            have hGvw : G.Adj v w := hw.1.1
            have hnot_rem : ¬ G_rem.Adj v w := hno_Grem_in_K K hK v hvK hvU w
            obtain ⟨_, K', hK', hvK', hwK'⟩ := adj_sdiff_delIntEdgesList ⟨hGvw, hnot_rem⟩
            have hEq : K' = K := by
              by_contra hne; exact Finset.disjoint_left.mp (hpw_disj K hK K' hK' (Ne.symm hne)) hvK hvK'
            rw [hEq] at hvK' hwK'
            have hv_notfU : v ∉ fU ⟨K, hK⟩ := fun h => hvU (Finset.mem_biUnion.mpr ⟨⟨K, List.mem_toFinset.mpr hK⟩, Finset.mem_attach _ _, h⟩)
            have hw_notfU : w ∉ fU ⟨K, hK⟩ := fun h => hw.1.2.2 (Finset.mem_biUnion.mpr ⟨⟨K, List.mem_toFinset.mpr hK⟩, Finset.mem_attach _ _, h⟩)
            refine ⟨⟨⟨hvK', hwK', hGvw⟩, hv_notfU, hw_notfU⟩, fun hRK => hw.2 ⟨hw.1, Or.inr ⟨⟨K, hK⟩, hRK⟩⟩⟩
          calc (G' \ R).degree v = ((G' \ R).neighborFinset v).card := ((G' \ R).card_neighborFinset_eq_degree v).symm
            _ ≤ ((deleteVertsEdges (inducedOn G K) (fU ⟨K, hK⟩) \ fR ⟨K, hK⟩).neighborFinset v).card := Finset.card_le_card hsub
            _ = (deleteVertsEdges (inducedOn G K) (fU ⟨K, hK⟩) \ fR ⟨K, hK⟩).degree v :=
                (deleteVertsEdges (inducedOn G K) (fU ⟨K, hK⟩) \ fR ⟨K, hK⟩).card_neighborFinset_eq_degree v
            _ ≤ β := hfB_deg ⟨K, hK⟩ v
        · push Not at hvK
          have hsub : (G' \ R).neighborFinset v ⊆ (G_rem \ R_rem).neighborFinset v := fun w hw => by
            rw [mem_neighborFinset] at hw ⊢
            have hGvw : G.Adj v w := hw.1.1
            have hrem : G_rem.Adj v w := by
              by_contra hnot_rem
              obtain ⟨_, K', hK', hvK', _⟩ := adj_sdiff_delIntEdgesList ⟨hGvw, hnot_rem⟩
              exact hvK K' hK' hvK'
            exact ⟨hrem, fun hRr => hw.2 ⟨hw.1, Or.inl ⟨hrem, hRr⟩⟩⟩
          calc (G' \ R).degree v = ((G' \ R).neighborFinset v).card := ((G' \ R).card_neighborFinset_eq_degree v).symm
            _ ≤ ((G_rem \ R_rem).neighborFinset v).card := Finset.card_le_card hsub
            _ = (G_rem \ R_rem).degree v := (G_rem \ R_rem).card_neighborFinset_eq_degree v
            _ ≤ β := hBrem_deg v
  exact le_trans (tauAB_le_of_coloring hcol) hU_card

/-- **Whole-`dkFam` Component-Split Arrowing**:
For ANY partition `Ks_R ⊆ Ks.toFinset` (`wR := ∑ K ∈ Ks_R, (K.card - 1) / 2`, `wB := w_tot - wR`)
and ANY `X` split into `rR + rB = X.card`:
`deleteVertsEdges (delIntEdgesList G Ks) X → dkFam (n.drop (wR + rR)) (m.drop (wB + rB)) d k`! -/
theorem arrowsFam_dkFam_comp_split {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (Ks_R : Finset (Finset (Fin N))) (hKsR : Ks_R ⊆ Ks.toFinset)
    (X : Finset (Fin N)) (rR rB : ℕ) (hr_eq : rR + rB = X.card) :
    let wR := ∑ K ∈ Ks_R, (K.card - 1) / 2
    let wB := ∑ K ∈ Ks.toFinset \ Ks_R, (K.card - 1) / 2
    ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X)
      (dkFam (n.drop (wR + rR)) (m.drop (wB + rB)) d k) := by
  intro wR wB ⟨p1, p2⟩ hp
  rcases mem_dkFam_iff.mp hp with ⟨⟨hp1_ne, hp2_ne⟩, x, c, hxd, hck, hp1_eq, hp2_eq⟩
  dsimp only at hp1_ne hp2_ne hp1_eq hp2_eq
  -- Construct `(a, b) ∈ dkFam n m d k` at the SAME `(x, c)`!
  set a := dropSeqIter (n.drop x) c
  set b := dropSeqIter (m.drop (d - x)) (k - c)
  have hp1_drop : p1 = a.drop (wR + rR) := by
    rw [hp1_eq, List.drop_drop, Nat.add_comm (wR + rR) x, ← List.drop_drop]
    exact (dropSeqIter_drop_comm hn.2.2.drop (wR + rR) c).symm
  have hp2_drop : p2 = b.drop (wB + rB) := by
    rw [hp2_eq, List.drop_drop, Nat.add_comm (wB + rB) (d - x), ← List.drop_drop]
    exact (dropSeqIter_drop_comm hm.2.2.drop (wB + rB) (k - c)).symm
  have ha_ne : a ≠ [] := by
    intro hnil; rw [hnil, List.drop_nil] at hp1_drop; exact hp1_ne hp1_drop
  have hb_ne : b ≠ [] := by
    intro hnil; rw [hnil, List.drop_nil] at hp2_drop; exact hp2_ne hp2_drop
  have hab_mem : (a, b) ∈ dkFam n m d k :=
    mem_dkFam_iff.mpr ⟨⟨ha_ne, hb_ne⟩, x, c, hxd, hck, rfl, rfl⟩
  have hval := isValidFam_dkFam hn hm d k (a, b) hab_mem
  have ha_len : wR + rR < a.length := by
    by_contra hge; push Not at hge
    rw [List.drop_eq_nil_iff.mpr (by omega)] at hp1_drop; exact hp1_ne hp1_drop
  have hb_len : wB + rB < b.length := by
    by_contra hge; push Not at hge
    rw [List.drop_eq_nil_iff.mpr (by omega)] at hp2_drop; exact hp2_ne hp2_drop
  have hwR_eq : ∑ K ∈ Ks_R, K.card / 2 = wR := Finset.sum_congr rfl (fun K hK => by
    have := lovaszComp_card_eq (hcomp K (List.mem_toFinset.mp (hKsR hK))); omega)
  have hwB_eq : ∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2 = wB := Finset.sum_congr rfl (fun K hK => by
    have := lovaszComp_card_eq (hcomp K (List.mem_toFinset.mp (Finset.sdiff_subset hK))); omega)
  -- Apply `arrows_of_comp_bipartition` directly!
  obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq (show rR ≤ X.card by omega)
  have hXB_card : (X \ X_R).card = rB := by rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card]; omega
  have hArrH := arrows_of_comp_bipartition hval.1 hval.2 (hG (a, b) hab_mem) Ks hdisj X Ks_R hKsR X_R hXR_sub
    (by rw [hwR_eq, hXR_card]; exact ha_len) (by rw [hwB_eq, hXB_card]; exact hb_len)
  rw [hwR_eq, hwB_eq, hXR_card, hXB_card] at hArrH
  subst hp1_drop; subst hp2_drop
  exact hArrH

/-- Positive total deletion strictly decreases the target, even after an additional shift. -/
lemma targetLFam_dkFam_drop_add_lt {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k wR wB r : ℕ} (hne_F : (dkFam n m d k).Nonempty)
    (hw : 1 ≤ wR + wB) :
    targetLFam (dkFam (n.drop wR) (m.drop wB) (d + r) k) < targetLFam (dkFam n m d k) := by
  set F := dkFam n m d k
  set F' := dkFam (n.drop wR) (m.drop wB) (d + r) k
  have hF := isValidFam_dkFam hn hm d k
  have hdrop_mem : ∀ q ∈ F', ∃ (a b : List ℕ) (da db : ℕ),
      (a, b) ∈ F ∧ 1 ≤ da + db ∧ q.1 = a.drop da ∧ q.2 = b.drop db := by
    intro q hq
    rcases mem_dkFam_iff.mp hq with ⟨⟨hq1_ne, hq2_ne⟩, x, c, hxd, hck, hq1_eq, hq2_eq⟩
    set x₀ := min x d
    set da := wR + (x - x₀)
    set db := wB + ((d + r - x) - (d - x₀))
    set a := dropSeqIter (n.drop x₀) c
    set b := dropSeqIter (m.drop (d - x₀)) (k - c)
    have hq1_a : q.1 = a.drop da := by
      rw [hq1_eq, List.drop_drop]
      have h1 : wR + x = x₀ + da := by dsimp only [x₀, da]; omega
      rw [h1, ← List.drop_drop, dropSeqIter_drop_comm hn.2.2.drop]
    have hq2_b : q.2 = b.drop db := by
      rw [hq2_eq, List.drop_drop]
      have h2 : wB + (d + r - x) = (d - x₀) + db := by dsimp only [x₀, db]; omega
      rw [h2, ← List.drop_drop, dropSeqIter_drop_comm hm.2.2.drop]
    have ha_ne : a ≠ [] := by intro h; rw [h, List.drop_nil] at hq1_a; exact hq1_ne hq1_a
    have hb_ne : b ≠ [] := by intro h; rw [h, List.drop_nil] at hq2_b; exact hq2_ne hq2_b
    exact ⟨a, b, da, db, mem_dkFam_iff.mpr ⟨⟨ha_ne, hb_ne⟩, x₀, c, Nat.min_le_right x d, hck, rfl, rfl⟩,
      by dsimp only [da, db]; omega, hq1_a, hq2_b⟩
  have hlen_lt : ∀ q ∈ F', q.1.length + q.2.length - 1 < lenFam F := by
    intro q hq
    obtain ⟨a, b, da, db, hp_mem, hpos_d, hq1_a, hq2_b⟩ := hdrop_mem q hq
    have hlen_p : a.length + b.length - 1 ≤ lenFam F :=
      Finset.le_sup (f := fun p : List ℕ × List ℕ => p.1.length + p.2.length - 1) hp_mem
    have hq1_len : q.1.length = a.length - da := by rw [hq1_a, List.length_drop]
    have hq2_len : q.2.length = b.length - db := by rw [hq2_b, List.length_drop]
    have hq1_pos : 1 ≤ q.1.length := List.length_pos_iff.mpr (mem_dkFam_iff.mp hq).1.1
    have hq2_pos : 1 ≤ q.2.length := List.length_pos_iff.mpr (mem_dkFam_iff.mp hq).1.2
    omega
  have hell_le : ∀ t, ellFam F' t ≤ ellFam F t := by
    intro t
    unfold ellFam
    refine Finset.sup_le (fun q hq => ?_)
    obtain ⟨a, b, da, db, hp_mem, _, hq1_a, hq2_b⟩ := hdrop_mem q hq
    have hval := hF (a, b) hp_mem
    have hle_ab : ellPair q.1 q.2 t ≤ ellPair a b t := by
      unfold ellPair ell
      refine Finset.sup_le (fun ⟨i, j⟩ hij => ?_)
      have hlen1 : q.1.length = a.length - da := by rw [hq1_a, List.length_drop]
      have hlen2 : q.2.length = b.length - db := by rw [hq2_b, List.length_drop]
      have hi_lt : i.val < a.length := by have := i.isLt; omega
      have hj_lt : j.val < b.length := by have := j.isLt; omega
      have hmem : ((⟨i.val, hi_lt⟩ : Fin a.length), (⟨j.val, hj_lt⟩ : Fin b.length)) ∈
          Finset.univ.filter (fun ij : Fin a.length × Fin b.length => ij.1.val + 1 + (ij.2.val + 1) = t) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩
      have hsup := Finset.le_sup (f := fun ij : Fin a.length × Fin b.length => a[ij.1] + b[ij.2] - 1) hmem
      have hqa : q.1[i.val] ≤ a[i.val]'hi_lt := by
        have hdrop_elem : (a.drop da)[i.val]'(by rw [← hq1_a]; exact i.isLt) =
            a[da + i.val]'(by have := i.isLt; omega) := List.getElem_drop
        have hq1_i : q.1[i.val] = a[da + i.val]'(by have := i.isLt; omega) := by
          simp [hq1_a]
        rw [hq1_i]
        exact isValidSeq_antitone hval.1
          (show (⟨i.val, hi_lt⟩ : Fin a.length) ≤ ⟨da + i.val, by have := i.isLt; omega⟩ from Fin.mk_le_mk.mpr (by omega))
      have hqb : q.2[j.val] ≤ b[j.val]'hj_lt := by
        have hdrop_elem : (b.drop db)[j.val]'(by rw [← hq2_b]; exact j.isLt) =
            b[db + j.val]'(by have := j.isLt; omega) := List.getElem_drop
        have hq2_j : q.2[j.val] = b[db + j.val]'(by have := j.isLt; omega) := by
          simp [hq2_b]
        rw [hq2_j]
        exact isValidSeq_antitone hval.2
          (show (⟨j.val, hj_lt⟩ : Fin b.length) ≤ ⟨db + j.val, by have := j.isLt; omega⟩ from Fin.mk_le_mk.mpr (by omega))
      simp only [Fin.getElem_fin] at hsup ⊢; omega
    have hsupF : ellPair a b t ≤ F.sup (fun p : List ℕ × List ℕ => ellPair p.1 p.2 t) :=
      Finset.le_sup (f := fun p : List ℕ × List ℕ => ellPair p.1 p.2 t) hp_mem
    exact le_trans hle_ab hsupF
  have hlenF_pos : 1 ≤ lenFam F := by
    obtain ⟨p, hp⟩ := hne_F
    have h1 := isValidSeq_length_pos (hF p hp).1; have h2 := isValidSeq_length_pos (hF p hp).2
    have := Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp
    change p.1.length + p.2.length - 1 ≤ lenFam F at this; omega
  have hlenF'_lt : lenFam F' < lenFam F := by
    by_cases hemp : F' = ∅
    · have h0 : lenFam (∅ : Finset (List ℕ × List ℕ)) = 0 := rfl
      rw [hemp, h0]; omega
    · obtain ⟨q, hq, hqmax⟩ := Finset.exists_mem_eq_sup F' (Finset.nonempty_iff_ne_empty.mpr hemp)
        (fun p : List ℕ × List ℕ => p.1.length + p.2.length - 1)
      change lenFam F' = q.1.length + q.2.length - 1 at hqmax
      rw [hqmax]; exact hlen_lt q hq
  rw [targetLFam_eq_sum_of_ge (M := lenFam F + 1) (by omega),
      targetLFam_eq_sum_of_ge (M := lenFam F + 1) le_rfl]
  refine Finset.sum_lt_sum (fun t _ => hell_le t) ⟨lenFam F + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
  rw [ellFam_eq_zero_of_gt (by omega)]
  exact ellFam_pos_of_mem_Icc hF hne_F (by omega) le_rfl

end Erdos561
