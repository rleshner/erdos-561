module

public import Erdos561.Step3.Step3Closure

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### Part 1: Orientation, Parity, and `¬ HasABColoring` Helpers -/

/-- If `G → (starForestL a, starForestL b)` with `a[0] = α + 1` and `b[0] = β + 1`,
then `G` admits NO `(α, β)`-coloring. -/
lemma not_hasABColoring_of_arrows_heads {N α β : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (ha0 : α + 1 ≤ a[0]'(isValidSeq_length_pos ha))
    (hb0 : β + 1 ≤ b[0]'(isValidSeq_length_pos hb)) :
    ¬ HasABColoring G α β := by
  intro ⟨R, hRle, hRdeg, hBdeg⟩
  have h1 := isValidSeq_length_pos ha
  have h2 := isValidSeq_length_pos hb
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    have hdegR := hRdeg (c ⟨⟨0, h1⟩, 0⟩)
    have hge : a[0]'h1 ≤ R.degree (c ⟨⟨0, h1⟩, 0⟩) := by
      rw [← R.card_neighborFinset_eq_degree]
      let f : Fin (a[0]'h1) → Fin N := fun k =>
        c ⟨⟨0, h1⟩, ⟨k.val + 1, by simp only [Fin.getElem_fin]; omega⟩⟩
      have hinj : Function.Injective f := fun k₁ k₂ hk => by
        have h1' := c.injective hk
        have h2' := eq_of_heq (Sigma.mk.inj h1').2
        exact Fin.ext (by have := congrArg Fin.val h2'; dsimp only at this; omega)
      have hsub : Finset.univ.image f ⊆ R.neighborFinset (c ⟨⟨0, h1⟩, 0⟩) := by
        intro v hv; rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact c.toHom.map_rel (by
          unfold starForestL; rw [starForest_adj]
          exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hc
      exact hc
    omega
  · obtain ⟨c⟩ := hblue
    have hdegB := hBdeg (c ⟨⟨0, h2⟩, 0⟩)
    have hge : b[0]'h2 ≤ (G \ R).degree (c ⟨⟨0, h2⟩, 0⟩) := by
      rw [← (G \ R).card_neighborFinset_eq_degree]
      let f : Fin (b[0]'h2) → Fin N := fun k =>
        c ⟨⟨0, h2⟩, ⟨k.val + 1, by simp only [Fin.getElem_fin]; omega⟩⟩
      have hinj : Function.Injective f := fun k₁ k₂ hk => by
        have h1' := c.injective hk
        have h2' := eq_of_heq (Sigma.mk.inj h1').2
        exact Fin.ext (by have := congrArg Fin.val h2'; dsimp only at this; omega)
      have hsub : Finset.univ.image f ⊆ (G \ R).neighborFinset (c ⟨⟨0, h2⟩, 0⟩) := by
        intro v hv; rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact c.toHom.map_rel (by
          unfold starForestL; rw [starForest_adj]
          exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hc
      exact hc
    omega

/-- In Branch I (`α + β = D`, `Δ(G) ≤ D`, `¬ HasABColoring G α β`), `α` and `β` cannot both be even. -/
lemma not_even_even_of_not_hasABColoring {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    (hsum : α + β = D) (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hnoCol : ¬ HasABColoring G α β) :
    ¬ (Even α ∧ Even β) := by
  rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  have hcol : HasABColoring G (2 * p) (2 * q) :=
    hasABColoring_even_even G p q (fun v => by have := hdeg v; omega)
  have hα : 2 * p = α := by omega
  have hβ : 2 * q = β := by omega
  rw [hα, hβ] at hcol
  exact hnoCol hcol

/-! ### Part 2: Branch I Lovász Component Structural Bounds & `tauAB` Upper Bounds -/

/-- When `3 ≤ α`, `5 ≤ D`, and `LovaszComp G D α β K`:
- `3 * bdryDef G D K < D`,
- `max 1 (bdryDef G D K) + 1 ≤ (D - bdryDef G D K) / 2`,
- `2 ≤ (D - bdryDef G D K) / 2`,
- `3 ≤ (K.card - 1) / 2`. -/
lemma branch1_lovaszComp_bounds {N D α β : ℕ} (hD : 5 ≤ D) (hα : 3 ≤ α)
    {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hK : LovaszComp G D α β K) :
    3 * bdryDef G D K < D ∧
    max 1 (bdryDef G D K) + 1 ≤ (D - bdryDef G D K) / 2 ∧
    2 ≤ (D - bdryDef G D K) / 2 ∧
    3 ≤ (K.card - 1) / 2 := by
  have hb_lt : 3 * bdryDef G D K < D := lt_of_le_of_lt (Nat.mul_le_mul_right _ hα) hK.hab_lt
  have hpar := hK.hb_par
  have hmax : max 1 (bdryDef G D K) + 1 ≤ (D - bdryDef G D K) / 2 := by
    by_cases hb0 : bdryDef G D K = 0
    · rw [hb0, Nat.sub_zero, max_eq_left (Nat.zero_le 1)]
      omega
    · rw [max_eq_right (by omega : 1 ≤ bdryDef G D K)]
      omega
  have he2 : 2 ≤ (D - bdryDef G D K) / 2 := by omega
  have hw3 : 3 ≤ (K.card - 1) / 2 := by
    have hcard := lovaszComp_card_eq hK
    have hge := hK.hge
    by_cases hodd : Odd D
    · have := hK.hge_odd hodd; omega
    · omega
  exact ⟨hb_lt, hmax, he2, hw3⟩

/-- Summing `branch1_lovaszComp_bounds` across `Ks`:
`(Ks.map (fun K => max 1 (bdryDef G D K))).sum + Ks.length ≤ e_const`,
`2 * Ks.length ≤ e_const`, and `3 * Ks.length ≤ w_tot`. -/
lemma branch1_Ks_sum_bounds {N D α β : ℕ} (hD : 5 ≤ D) (hα : 3 ≤ α)
    {G : SimpleGraph (Fin N)} (Ks : List (Finset (Fin N)))
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K) :
    (Ks.map (fun K => max 1 (bdryDef G D K))).sum + Ks.length ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum ∧
    2 * Ks.length ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum ∧
    3 * Ks.length ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum := by
  induction Ks with
  | nil => simp
  | cons K L ih =>
    have hK := branch1_lovaszComp_bounds hD hα (hcomp K (List.mem_cons_self ..))
    have hih := ih (fun C hC => hcomp C (List.mem_cons_of_mem _ hC))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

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
    have hKcomp := hcomp K hK
    have hsp := delIntEdges_degree_inside G K v hv
    rw [hKcomp.hdeg_G v hv] at hsp
    have hnb : G_rem.neighborFinset v = (delIntEdges G K).neighborFinset v := by
      ext w; simp only [mem_neighborFinset, delIntEdges_adj]
      constructor
      · intro hw
        refine ⟨delIntEdgesList_le G Ks hw, fun ⟨_, hwK⟩ => ?_⟩
        have haux : ∀ L : List (Finset (Fin N)), K ∈ L → ∀ (H : SimpleGraph (Fin N)), ¬ (delIntEdgesList H L).Adj v w := by
          intro L hKL; induction L with
          | nil => simp at hKL
          | cons K' L' ihL =>
            intro H; rcases List.mem_cons.mp hKL with rfl | hmem
            · intro h1; exact ((delIntEdges_adj H K v w).mp (delIntEdgesList_le (delIntEdges H K) L' h1)).2 ⟨hv, hwK⟩
            · exact ihL hmem (delIntEdges H K')
        exact haux Ks hK G hw
      · rintro ⟨hGvw, hnotK⟩
        have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
            (∀ K' ∈ L, K' ≠ K → v ∉ K') → ∀ (H : SimpleGraph (Fin N)), H.Adj v w → (delIntEdgesList H L).Adj v w := by
          intro L; induction L with
          | nil => intro _ _ H hH; exact hH
          | cons K' L' ihL =>
            intro hpd hnot H hH
            refine ihL (List.pairwise_cons.mp hpd).2 (fun K'' hK'' => hnot K'' (List.mem_cons_of_mem _ hK'')) (delIntEdges H K') ?_
            rw [delIntEdges_adj]
            refine ⟨hH, fun ⟨hv', hw'⟩ => ?_⟩
            by_cases hEq : K' = K
            · subst hEq; exact hnotK ⟨hv', hw'⟩
            · exact hnot K' (List.mem_cons_self ..) hEq hv'
        have hnot_other : ∀ K' ∈ Ks, K' ≠ K → v ∉ K' := by
          have hpw_disj : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
              ∀ K₁ ∈ L, ∀ K₂ ∈ L, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
            intro L; induction L with
            | nil => intro _ _ h; cases h
            | cons A L' ihL =>
              intro hP K₁ h₁ K₂ h₂ hne
              rw [List.pairwise_cons] at hP
              rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
              · exact absurd rfl hne
              · exact hP.1 K₂ h₂'
              · exact (hP.1 K₁ h₁').symm
              · exact ihL hP.2 K₁ h₁' K₂ h₂' hne
          intro K' hK' hne hv'
          exact Finset.disjoint_left.mp (hpw_disj Ks hdisj K hK K' hK' hne.symm) hv hv'
        exact haux Ks hdisj hnot_other G hGvw
    rw [← G_rem.card_neighborFinset_eq_degree, hnb, (delIntEdges G K).card_neighborFinset_eq_degree]
    omega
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
    have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
        ∀ K₁ ∈ L, ∀ K₂ ∈ L, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
      intro L; induction L with
      | nil => intro _ _ h; cases h
      | cons A L' ihL =>
        intro hP K₁ h₁ K₂ h₂ hne
        rw [List.pairwise_cons] at hP
        rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
        · exact absurd rfl hne
        · exact hP.1 K₂ h₂'
        · exact (hP.1 K₁ h₁').symm
        · exact ihL hP.2 K₁ h₁' K₂ h₂' hne
    exact haux Ks hdisj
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

/-- Corollary for Branch I (`D ≥ 5, α ≥ 3`): `tauAB G α β + Ks.length ≤ e_const`! -/
lemma tauAB_add_len_le_e_const_branch1 {N D α β : ℕ} (hD : 5 ≤ D) (hα : 3 ≤ α)
    {G : SimpleGraph (Fin N)} (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (hrem_col : HasABColoring (delIntEdgesList G Ks) α β) :
    tauAB G α β + Ks.length ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum := by
  have h1 := tauAB_le_sum_max_one_bdry Ks hdisj hcomp hrem_col
  have h2 := (branch1_Ks_sum_bounds hD hα Ks hcomp).1
  omega

/-! ### Part 3: `dkFam` Component-Split Arrowing & IH Wrapper -/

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
    have hx_lt : x < n.length := by
      by_contra hge; push Not at hge
      have hnil : (n.drop (wR + rR)).drop x = [] := by rw [List.drop_drop, List.drop_eq_nil_iff]; omega
      rw [hnil] at hp1_eq; exact hp1_ne (by simpa [dropSeqIter] using hp1_eq)
    exact (dropSeqIter_drop_comm (isValidSeq_drop hn x hx_lt).2.2 (wR + rR) c).symm
  have hp2_drop : p2 = b.drop (wB + rB) := by
    rw [hp2_eq, List.drop_drop, Nat.add_comm (wB + rB) (d - x), ← List.drop_drop]
    have hdx_lt : d - x < m.length := by
      by_contra hge; push Not at hge
      have hnil : (m.drop (wB + rB)).drop (d - x) = [] := by rw [List.drop_drop, List.drop_eq_nil_iff]; omega
      rw [hnil] at hp2_eq; exact hp2_ne (by simpa [dropSeqIter] using hp2_eq)
    exact (dropSeqIter_drop_comm (isValidSeq_drop hm (d - x) hdx_lt).2.2 (wB + rB) (k - c)).symm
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

/-- Dropping a positive total from `n` and/or `m` strictly decreases `targetLFam (dkFam n m d k)`
whenever `dkFam n m d k` is nonempty! -/
lemma targetLFam_dkFam_drop_lt {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k wR wB : ℕ} (hpos : 1 ≤ wR + wB)
    (hne : (dkFam n m d k).Nonempty) :
    targetLFam (dkFam (n.drop wR) (m.drop wB) d k) < targetLFam (dkFam n m d k) := by
  have hsub : dkFam (n.drop wR) (m.drop wB) d k ⊆ dkFam n m (d + (wR + wB)) k := by
    intro p hp
    rcases mem_dkFam_iff.mp hp with ⟨hne_p, x, c, hxd, hck, hp1, hp2⟩
    refine mem_dkFam_iff.mpr ⟨hne_p, wR + x, c, by omega, hck, ?_, ?_⟩
    · rw [hp1, List.drop_drop]
    · rw [hp2, List.drop_drop]; congr 2; omega
  have hle_shift : targetLFam (dkFam (n.drop wR) (m.drop wB) d k) ≤
      targetLFam (dkFam n m (d + (wR + wB)) k) := by
    set F₁ := dkFam (n.drop wR) (m.drop wB) d k
    set F₂ := dkFam n m (d + (wR + wB)) k
    have hlen : lenFam F₁ ≤ lenFam F₂ := Finset.sup_mono hsub
    rw [targetLFam_eq_sum_of_ge (M := lenFam F₂ + 1) (by omega),
        targetLFam_eq_sum_of_ge (M := lenFam F₂ + 1) le_rfl]
    exact Finset.sum_le_sum (fun r _ => Finset.sup_mono hsub)
  have hshift := targetLFam_dkFam_shift hn hm d k (wR + wB)
  have hF := isValidFam_dkFam hn hm d k
  have hsum_orig := targetLFam_eq_sum_layerW hF
  have hell_pos : 1 ≤ ellFam (dkFam n m d k) 2 := by
    obtain ⟨p, hp⟩ := hne
    have h1 := isValidSeq_length_pos (hF p hp).1
    have h2 := isValidSeq_length_pos (hF p hp).2
    have hlen1 : 1 ≤ lenFam (dkFam n m d k) := by
      have hle : p.1.length + p.2.length - 1 ≤ lenFam (dkFam n m d k) :=
        Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp
      omega
    exact ellFam_pos_of_mem_Icc hF ⟨p, hp⟩ le_rfl (by omega)
  have hW1_pos : 1 ≤ layerW (dkFam n m d k) 1 := by
    unfold layerW
    obtain ⟨p, hp⟩ := hne
    have h1 := isValidSeq_length_pos (hF p hp).1
    have h2 := isValidSeq_length_pos (hF p hp).2
    have hlen1 : 1 ≤ lenFam (dkFam n m d k) := by
      have hle : p.1.length + p.2.length - 1 ≤ lenFam (dkFam n m d k) :=
        Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp
      omega
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hell_pos⟩⟩
  have hlt : targetLFam (dkFam n m (d + (wR + wB)) k) < targetLFam (dkFam n m d k) := by
    rw [hshift, hsum_orig]
    exact Finset.sum_lt_sum (fun h _ => Nat.sub_le _ _)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hell_pos⟩, by omega⟩
  omega

/-- **`dkFam` Component-Split IH Wrapper**:
For ANY `Ks_R ⊆ Ks.toFinset` and `rR + rB = X.card` with `1 ≤ w_tot + X.card`:
`D * (w_tot + X.card) + e_const + targetLFam (dkFam (n.drop (wR + rR)) (m.drop (wB + rB)) d k) ≤ G.edgeSet.ncard`! -/
lemma dkFam_comp_split_ih_bound {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hne : (dkFam n m d k).Nonempty)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (Ks_R : Finset (Finset (Fin N))) (hKsR : Ks_R ⊆ Ks.toFinset)
    (X : Finset (Fin N)) (rR rB : ℕ) (hr_eq : rR + rB = X.card)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hpos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) :
    let wR := ∑ K ∈ Ks_R, (K.card - 1) / 2
    let wB := ∑ K ∈ Ks.toFinset \ Ks_R, (K.card - 1) / 2
    D * ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      targetLFam (dkFam (n.drop (wR + rR)) (m.drop (wB + rB)) d k) ≤ G.edgeSet.ncard := by
  intro wR wB
  have hw_sum : wR + wB = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    dsimp only [wR, wB]
    rw [add_comm, Finset.sum_sdiff hKsR, List.sum_toFinset _ hnd]
  have hDmul : D * ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) =
      D * (Ks.map (fun K => (K.card - 1) / 2)).sum + D * X.card := Nat.mul_add D _ _
  by_cases hvalid : wR + rR < n.length ∧ wB + rB < m.length
  · have hArrH := arrowsFam_dkFam_comp_split hn hm hG Ks hdisj hcomp Ks_R hKsR X rR rB hr_eq
    have hlt := targetLFam_dkFam_drop_lt hn hm (wR := wR + rR) (wB := wB + rB) (by omega) hne
    have hIH_res := hIH (isValidSeq_drop hn _ hvalid.1) (isValidSeq_drop hm _ hvalid.2) hArrH hlt
    omega
  · have hemp : dkFam (n.drop (wR + rR)) (m.drop (wB + rB)) d k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      rcases mem_dkFam_iff.mp hp with ⟨⟨hp1_ne, hp2_ne⟩, x, c, _, _, hp1, hp2⟩
      rcases not_and_or.mp hvalid with h1 | h2
      · have : (n.drop (wR + rR)).drop x = [] := by rw [List.drop_drop, List.drop_eq_nil_iff]; omega
        rw [this] at hp1; exact hp1_ne (by simpa [dropSeqIter] using hp1)
      · have : (m.drop (wB + rB)).drop (d - x) = [] := by rw [List.drop_drop, List.drop_eq_nil_iff]; omega
        rw [this] at hp2; exact hp2_ne (by simpa [dropSeqIter] using hp2)
    rw [hemp, targetLFam_empty]; omega

/-! ### Part 4: Pure Branch I Shift Closure (3 Lines!) -/

/-- **Pure Branch I Shift Closure**:
Whenever `layerW (dkFam n m d k) (D + 1) ≤ e_const` and `hshift` holds for `(Ks, X)`,
`shift_ih_bound` closes `targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard` immediately! -/
theorem dkFam_step3_branch1_shift {N D α β : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_le : layerW (dkFam n m d k) (D + 1) ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hpos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hshift : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)) :
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard := by
  have hsh := shift_ih_bound hn hm hG hell hIH Ks hnd hdisj hcomp he_del X he_X hpos hshift
  dsimp only at hsh
  have hsum_le := (sum_layerW_min_bounds (F := dkFam n m d k) (D := D)
    (Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) (by omega)).2
  have hmin_le : min (layerW (dkFam n m d k) (D + 1))
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) ≤
      layerW (dkFam n m d k) (D + 1) := min_le_left _ _
  omega

/-! ### Part 5: `δ`-Shift Theorem (`shift_dkFam_plus_delta`) -/

/-- Helper: Bipartition `Ks` with ONE split component `K_star` (`U ⊆ K_star` Red, `K_star \ U` Blue)
plus `X = X_R ⊔ X_B`.
Red absorbs at most `(∑ K ∈ Ks_R, K.card / 2) + U.card + X_R.card` stars of `a`,
Blue absorbs at most `(∑ K ∈ Ks_B, K.card / 2) + (K_star.card - U.card) / 2 + (X \ X_R).card` stars of `b`! -/
theorem arrows_of_comp_split_one {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint)
    (X : Finset (Fin N)) (X_R : Finset (Fin N)) (_hXR_sub : X_R ⊆ X)
    (K_star : Finset (Fin N)) (hKstar : K_star ∈ Ks.toFinset)
    (U : Finset (Fin N)) (hU_sub : U ⊆ K_star)
    (Ks_R : Finset (Finset (Fin N))) (hKsR_sub : Ks_R ⊆ Ks.toFinset.erase K_star)
    (r₁ r₂ : ℕ)
    (hr₁_ge : (∑ K ∈ Ks_R, K.card / 2) + U.card + X_R.card ≤ r₁)
    (hr₂_ge : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks_R, K.card / 2) +
      (K_star.card - U.card) / 2 + (X \ X_R).card ≤ r₂)
    (hr₁_lt : r₁ < a.length) (hr₂_lt : r₂ < b.length) :
    Arrows (deleteVertsEdges (delIntEdgesList G Ks) X)
      (starForestL (a.drop r₁)) (starForestL (b.drop r₂)) := by
  set G_rem := delIntEdgesList G Ks
  set Hp := deleteVertsEdges G_rem X
  set Ks_B := (Ks.toFinset.erase K_star) \ Ks_R
  set X_B := X \ X_R
  intro R_H hR_Hle
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => R_H.Adj x y ∨
        (G.Adj x y ∧ (∃ K ∈ Ks_R, x ∈ K ∧ y ∈ K)) ∨
        (G.Adj x y ∧ x ∈ K_star ∧ y ∈ K_star ∧ (x ∈ U ∨ y ∈ U)) ∨
        (G.Adj x y ∧ (x ∈ X_R ∨ y ∈ X_R))
      symm := ⟨fun _ _ h => by
        rcases h with h1 | ⟨h1, K, hK, hx, hy⟩ | ⟨h1, hx, hy, hU⟩ | ⟨h1, hX⟩
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inl ⟨h1.symm, K, hK, hy, hx⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, hy, hx, hU.symm⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, hX.symm⟩))⟩
      loopless := ⟨fun x h => by
        rcases h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact R_H.loopless.irrefl x h1
        · exact G.loopless.irrefl x h1
        · exact G.loopless.irrefl x h1
        · exact G.loopless.irrefl x h1⟩ }
  have hRle : R ≤ G := fun x y h => by
    rcases h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact delIntEdgesList_le G Ks (hR_Hle h1).1
    · exact h1
    · exact h1
    · exact h1
  have hpw_disj : ∀ K₁ ∈ Ks, ∀ K₂ ∈ Ks, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
    have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
        ∀ K₁ ∈ L, ∀ K₂ ∈ L, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
      intro L; induction L with
      | nil => intro _ _ h; cases h
      | cons A L' ihL =>
        intro hP K₁ h₁ K₂ h₂ hne
        rw [List.pairwise_cons] at hP
        rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
        · exact absurd rfl hne
        · exact hP.1 K₂ h₂'
        · exact (hP.1 K₁ h₁').symm
        · exact ihL hP.2 K₁ h₁' K₂ h₂' hne
    exact haux Ks hdisj
  rcases hArr R hRle with hred | hblue
  · left
    obtain ⟨c⟩ := hred
    let I_K : Finset (Fin a.length) := Finset.univ.filter (fun i =>
      ∃ l : Fin a[i], ∃ K ∈ Ks_R, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
    let I_U : Finset (Fin a.length) := Finset.univ.filter (fun i =>
      ∃ l : Fin a[i], c ⟨i, 0⟩ ∈ U ∨ c ⟨i, l.succ⟩ ∈ U)
    let I_X : Finset (Fin a.length) := Finset.univ.filter (fun i =>
      ∃ l : Fin a[i], c ⟨i, 0⟩ ∈ X_R ∨ c ⟨i, l.succ⟩ ∈ X_R)
    have hIK_le : I_K.card ≤ ∑ K ∈ Ks_R, K.card / 2 := by
      let R_Ks : SimpleGraph (Fin N) :=
        { Adj := fun x y => R.Adj x y ∧ ∃ K ∈ Ks_R, x ∈ K ∧ y ∈ K
          symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
          loopless := ⟨fun x ⟨h1, _⟩ => R.loopless.irrefl x h1⟩ }
      have hsub : I_K ⊆ Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], R_Ks.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) := by
        intro i hi; rcases Finset.mem_filter.mp hi with ⟨_, l, K, hK, hx, hy⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, ?_, K, hK, hx, hy⟩
        exact c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      refine le_trans (Finset.card_le_card hsub) ?_
      simpa using star_absorb_le_half_sum (R_K := R_Ks) c (fun _ _ h => h.2)
    have hIU_le : I_U.card ≤ U.card := by
      let R_U : SimpleGraph (Fin N) :=
        { Adj := fun x y => R.Adj x y ∧ (x ∈ U ∨ y ∈ U)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
          loopless := ⟨fun x ⟨h1, _⟩ => R.loopless.irrefl x h1⟩ }
      have hsub : I_U ⊆ Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], R_U.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) := by
        intro i hi; rcases Finset.mem_filter.mp hi with ⟨_, l, hU⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, ?_, hU⟩
        exact c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      refine le_trans (Finset.card_le_card hsub) ?_
      simpa using star_absorb_le_cover (R_K := R_U) c (fun _ _ h => h.2)
    have hIX_le : I_X.card ≤ X_R.card := by
      let R_X : SimpleGraph (Fin N) :=
        { Adj := fun x y => R.Adj x y ∧ (x ∈ X_R ∨ y ∈ X_R)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
          loopless := ⟨fun x ⟨h1, _⟩ => R.loopless.irrefl x h1⟩ }
      have hsub : I_X ⊆ Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], R_X.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) := by
        intro i hi; rcases Finset.mem_filter.mp hi with ⟨_, l, hX⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, ?_, hX⟩
        exact c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      refine le_trans (Finset.card_le_card hsub) ?_
      simpa using star_absorb_le_cover (R_K := R_X) c (fun _ _ h => h.2)
    have hcard_un : (I_K ∪ I_U ∪ I_X).card ≤ r₁ := by
      have h1 := Finset.card_union_le (I_K ∪ I_U) I_X
      have h2 := Finset.card_union_le I_K I_U
      omega
    exact starForestL_drop_of_absorbed ha r₁ hr₁_lt c (I_K ∪ I_U ∪ I_X) hcard_un (fun i hi l => by
      have hR_adj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      rcases hR_adj with hRH | ⟨_, K, hK, hx, hy⟩ | ⟨_, _, _, hU⟩ | ⟨_, hX⟩
      · exact hRH
      · exact absurd (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, K, hK, hx, hy⟩))) hi
      · exact absurd (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hU⟩))) hi
      · exact absurd (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hX⟩)) hi)
  · right
    obtain ⟨c⟩ := hblue
    let I_K : Finset (Fin b.length) := Finset.univ.filter (fun i =>
      ∃ l : Fin b[i], ∃ K ∈ Ks_B, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
    let I_U : Finset (Fin b.length) := Finset.univ.filter (fun i =>
      ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ K_star \ U ∧ c ⟨i, l.succ⟩ ∈ K_star \ U)
    let I_X : Finset (Fin b.length) := Finset.univ.filter (fun i =>
      ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ X_B ∨ c ⟨i, l.succ⟩ ∈ X_B)
    have hIK_le : I_K.card ≤ ∑ K ∈ Ks_B, K.card / 2 := by
      let B_Ks : SimpleGraph (Fin N) :=
        { Adj := fun x y => (G \ R).Adj x y ∧ ∃ K ∈ Ks_B, x ∈ K ∧ y ∈ K
          symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
          loopless := ⟨fun x ⟨h1, _⟩ => (G \ R).loopless.irrefl x h1⟩ }
      have hsub : I_K ⊆ Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], B_Ks.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) := by
        intro i hi; rcases Finset.mem_filter.mp hi with ⟨_, l, K, hK, hx, hy⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, ?_, K, hK, hx, hy⟩
        exact c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
      refine le_trans (Finset.card_le_card hsub) ?_
      simpa using star_absorb_le_half_sum (R_K := B_Ks) c (fun _ _ h => h.2)
    have hIU_le : I_U.card ≤ (K_star.card - U.card) / 2 := by
      let B_U : SimpleGraph (Fin N) :=
        { Adj := fun x y => (G \ R).Adj x y ∧ x ∈ K_star \ U ∧ y ∈ K_star \ U
          symm := ⟨fun _ _ ⟨h1, hx, hy⟩ => ⟨h1.symm, hy, hx⟩⟩
          loopless := ⟨fun x ⟨h1, _⟩ => (G \ R).loopless.irrefl x h1⟩ }
      have hsub : I_U ⊆ Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], B_U.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) := by
        intro i hi; rcases Finset.mem_filter.mp hi with ⟨_, l, hx, hy⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, ?_, hx, hy⟩
        exact c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
      have hle : I_U.card ≤ (K_star \ U).card / 2 := by
        refine le_trans (Finset.card_le_card hsub) ?_
        simpa using star_absorb_le_half_verts (R_K := B_U) c (fun _ _ h => h.2)
      rwa [Finset.card_sdiff_of_subset hU_sub] at hle
    have hIX_le : I_X.card ≤ X_B.card := by
      let B_X : SimpleGraph (Fin N) :=
        { Adj := fun x y => (G \ R).Adj x y ∧ (x ∈ X_B ∨ y ∈ X_B)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
          loopless := ⟨fun x ⟨h1, _⟩ => (G \ R).loopless.irrefl x h1⟩ }
      have hsub : I_X ⊆ Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], B_X.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) := by
        intro i hi; rcases Finset.mem_filter.mp hi with ⟨_, l, hX⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, ?_, hX⟩
        exact c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
      refine le_trans (Finset.card_le_card hsub) ?_
      simpa using star_absorb_le_cover (R_K := B_X) c (fun _ _ h => h.2)
    have hcard_un : (I_K ∪ I_U ∪ I_X).card ≤ r₂ := by
      have h1 := Finset.card_union_le (I_K ∪ I_U) I_X
      have h2 := Finset.card_union_le I_K I_U
      omega
    exact starForestL_drop_of_absorbed hb r₂ hr₂_lt c (I_K ∪ I_U ∪ I_X) hcard_un (fun i hi l => by
      have hB_adj : (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
      have hG_adj : G.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := hB_adj.1
      have hnotR : ¬ R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := hB_adj.2
      have hnotRH : ¬ R_H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := fun h => hnotR (Or.inl h)
      have hx_notXR : c ⟨i, 0⟩ ∉ X_R := fun h => hnotR (Or.inr (Or.inr (Or.inr ⟨hG_adj, Or.inl h⟩)))
      have hy_notXR : c ⟨i, l.succ⟩ ∉ X_R := fun h => hnotR (Or.inr (Or.inr (Or.inr ⟨hG_adj, Or.inr h⟩)))
      have hx_notXB : c ⟨i, 0⟩ ∉ X_B := fun h => hi (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, Or.inl h⟩))
      have hy_notXB : c ⟨i, l.succ⟩ ∉ X_B := fun h => hi (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, Or.inr h⟩))
      have hx_notX : c ⟨i, 0⟩ ∉ X := fun h => hx_notXB (Finset.mem_sdiff.mpr ⟨h, hx_notXR⟩)
      have hy_notX : c ⟨i, l.succ⟩ ∉ X := fun h => hy_notXB (Finset.mem_sdiff.mpr ⟨h, hy_notXR⟩)
      have hGrem_adj : G_rem.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
        by_contra hnotrem
        obtain ⟨_, K, hK, hxK, hyK⟩ := adj_sdiff_delIntEdgesList ⟨hG_adj, hnotrem⟩
        by_cases hEq : K = K_star
        · subst hEq
          have hx_notU : c ⟨i, 0⟩ ∉ U := fun h => hnotR (Or.inr (Or.inr (Or.inl ⟨hG_adj, hxK, hyK, Or.inl h⟩)))
          have hy_notU : c ⟨i, l.succ⟩ ∉ U := fun h => hnotR (Or.inr (Or.inr (Or.inl ⟨hG_adj, hxK, hyK, Or.inr h⟩)))
          exact hi (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, Finset.mem_sdiff.mpr ⟨hxK, hx_notU⟩,
              Finset.mem_sdiff.mpr ⟨hyK, hy_notU⟩⟩)))
        · by_cases hKR : K ∈ Ks_R
          · exact hnotR (Or.inr (Or.inl ⟨hG_adj, K, hKR, hxK, hyK⟩))
          · have hKB : K ∈ Ks_B := Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hK⟩, hKR⟩
            exact hi (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, K, hKB, hxK, hyK⟩)))
      exact ⟨⟨hGrem_adj, hx_notX, hy_notX⟩, hnotRH⟩)

/-- Helper: Greedily pack a finset `S` with weights `w` up to `T`:
either `∑ K ∈ S, w K ≤ T`, OR there exist `S_R ⊆ S` and `K_star ∈ S \ S_R` such that
`∑ K ∈ S_R, w K ≤ T < (∑ K ∈ S_R, w K) + w K_star`. -/
lemma greedy_pack_split_one {α : Type*} [DecidableEq α] (w : α → ℕ) (S : Finset α) (T : ℕ) :
    (∑ K ∈ S, w K ≤ T) ∨
    (∃ S_R ⊆ S, ∃ K_star ∈ S \ S_R, ∑ K ∈ S_R, w K ≤ T ∧ T < (∑ K ∈ S_R, w K) + w K_star) := by
  induction S using Finset.induction with
  | empty => left; simp
  | @insert a S' ha ih =>
    rcases ih with hle | ⟨S_R, hSR_sub, K_star, hK_mem, h1, h2⟩
    · by_cases hfit : w a + ∑ K ∈ S', w K ≤ T
      · left; rwa [Finset.sum_insert ha]
      · right
        refine ⟨S', Finset.subset_insert a S', a, ?_, hle, by omega⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self a S', ha⟩
    · right
      refine ⟨S_R, Finset.Subset.trans hSR_sub (Finset.subset_insert a S'), K_star, ?_, h1, h2⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hK_mem).1,
        (Finset.mem_sdiff.mp hK_mem).2⟩

/-- **`δ`-Shift Theorem (`shift_dkFam_plus_delta`)**:
Generalizes `shift_dkFam_w1_w2` to arbitrary `δ ≥ 0` by splitting AT MOST ONE component `K_star`!
Whenever every `K ∈ Ks` has `Odd K.card` and EITHER:
- `∀ K ∈ Ks, K.card / 2 ≤ X.card + 3 * δ + 1`, OR
- `∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ w_tot + X.card + δ + 1 ∧ ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 3 * δ + 1`,
then **`ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X) (dkFam n m (d + (w_tot + X.card + δ)) k)`**! -/
theorem shift_dkFam_plus_delta {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hodd : ∀ K ∈ Ks, Odd K.card)
    (X : Finset (Fin N)) (δ : ℕ)
    (hshift_d : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 3 * δ + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + δ + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 3 * δ + 1)) :
    ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X)
      (dkFam n m (d + ((Ks.map (fun K => K.card / 2)).sum + X.card + δ)) k) := by
  set w_tot := (Ks.map (fun K => K.card / 2)).sum
  set r := X.card
  have hsum_finset : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := List.sum_toFinset _ hnd
  have hcard_odd : ∀ K ∈ Ks.toFinset, K.card = 2 * (K.card / 2) + 1 := fun K hK => by
    rcases hodd K (List.mem_toFinset.mp hK) with ⟨w, hw⟩; omega
  -- Helper: given `S_R ⊆ Ks.toFinset`, `K_star ∈ Ks.toFinset \ S_R`, `r₁ + r₂ = w_tot + r + δ`,
  -- `w(S_R) ≤ r₁ < w(S_R) + w(K_star)`, and `w(K_star) ≤ r + 3 * δ + 1`, prove `Hp → (a.drop r₁, b.drop r₂)`!
  have hclose_one : ∀ {a b : List ℕ} (hqa : IsValidSeq a) (hqb : IsValidSeq b),
      Arrows G (starForestL a) (starForestL b) →
      ∀ (r₁ r₂ : ℕ), r₁ + r₂ = w_tot + r + δ → r₁ < a.length → r₂ < b.length →
      ∀ (S_R : Finset (Finset (Fin N))) (K_star : Finset (Fin N)),
      K_star ∈ Ks.toFinset → S_R ⊆ Ks.toFinset.erase K_star →
      ∑ K ∈ S_R, K.card / 2 ≤ r₁ → r₁ < (∑ K ∈ S_R, K.card / 2) + K_star.card / 2 →
      K_star.card / 2 ≤ r + 3 * δ + 1 →
      Arrows (deleteVertsEdges (delIntEdgesList G Ks) X)
        (starForestL (a.drop r₁)) (starForestL (b.drop r₂)) := by
    intro a b hqa hqb hArr r₁ r₂ hr12 hr₁_lt hr₂_lt S_R K_star hKstar hSR_sub hle hlt hw_le
    set wR := ∑ K ∈ S_R, K.card / 2
    set wB := ∑ K ∈ (Ks.toFinset.erase K_star) \ S_R, K.card / 2
    set ws := K_star.card / 2
    have hsum_all : wR + ws + wB = w_tot := by
      have h1 : ws + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
        rw [Finset.add_sum_erase _ (fun K : Finset (Fin N) => K.card / 2) hKstar, hsum_finset]
      have h2 : wB + wR = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hSR_sub
      omega
    have hKcard : K_star.card = 2 * ws + 1 := hcard_odd K_star hKstar
    set gapR := r₁ - wR
    set gapB := r₂ - wB
    have hgap_sum : gapR + gapB = ws + r + δ := by omega
    by_cases hside : gapR ≤ gapB
    · by_cases hgr : gapR ≤ r
      · -- Put `gapR` of `X` Red, rest of `X` + ALL of `K_star` Blue (`U = ∅`)!
        obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq (s := X) (n := gapR) hgr
        have hXB_card : (X \ X_R).card = r - gapR := by rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card]
        exact arrows_of_comp_split_one hqa hqb hArr Ks hdisj X X_R hXR_sub K_star hKstar ∅ (Finset.empty_subset _)
          S_R hSR_sub r₁ r₂ (by simp [hXR_card]; omega) (by simp [hXB_card, hKcard]; omega) hr₁_lt hr₂_lt
      · -- Put ALL of `X` Red (`X_R = X`), and `U ⊆ K_star` of size `j := gapR - r` Red!
        set j := gapR - r
        have hj_le : j ≤ K_star.card := by omega
        obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hj_le
        have h2j : 2 * j ≤ ws - r + δ := by omega
        have hj_2d : j ≤ 2 * δ := by omega
        exact arrows_of_comp_split_one hqa hqb hArr Ks hdisj X X Subset.rfl K_star hKstar U hU_sub
          S_R hSR_sub r₁ r₂ (by rw [hU_card]; omega)
          (by rw [Finset.sdiff_self, Finset.card_empty, hU_card, hKcard]; omega) hr₁_lt hr₂_lt
    · -- Symmetric: `gapB < gapR`! Swap `(a, b)` via `arrows_symm`!
      have hside' : gapB ≤ gapR := by omega
      set S_B := (Ks.toFinset.erase K_star) \ S_R
      have hSB_sub : S_B ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
      have hSB_comp : (Ks.toFinset.erase K_star) \ S_B = S_R := Finset.sdiff_sdiff_eq_self hSR_sub
      by_cases hgb : gapB ≤ r
      · obtain ⟨X_B, hXB_sub, hXB_card⟩ := Finset.exists_subset_card_eq (s := X) (n := gapB) hgb
        have hXR_card : (X \ X_B).card = r - gapB := by rw [Finset.card_sdiff_of_subset hXB_sub, hXB_card]
        exact arrows_symm (arrows_of_comp_split_one hqb hqa (arrows_symm hArr) Ks hdisj X X_B hXB_sub K_star hKstar
          ∅ (Finset.empty_subset _) S_B hSB_sub r₂ r₁
          (by simp [hXB_card]; omega) (by rw [hSB_comp]; simp [hXR_card, hKcard]; omega) hr₂_lt hr₁_lt)
      · set j := gapB - r
        have hj_le : j ≤ K_star.card := by omega
        obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hj_le
        have h2j : 2 * j ≤ ws - r + δ := by omega
        have hj_2d : j ≤ 2 * δ := by omega
        exact arrows_symm (arrows_of_comp_split_one hqb hqa (arrows_symm hArr) Ks hdisj X X Subset.rfl K_star hKstar
          U hU_sub S_B hSB_sub r₂ r₁
          (by dsimp only [S_B]; rw [hU_card]; omega)
          (by rw [hSB_comp, Finset.sdiff_self, Finset.card_empty, hU_card, hKcard]; omega) hr₂_lt hr₁_lt)
  -- Main proof for each `p ∈ dkFam n m (d + (w_tot + r + δ)) k`:
  intro ⟨p1, p2⟩ hp
  rcases mem_dkFam_iff.mp hp with ⟨⟨hne1, hne2⟩, x', c, hx', hc, hp1, hp2⟩
  dsimp only at hne1 hne2 hp1 hp2
  set y' := d + (w_tot + r + δ) - x'
  set x₀ := min x' d
  set y₀ := d - x₀
  set r₁ := x' - x₀
  set r₂ := y' - y₀
  have hr12 : r₁ + r₂ = w_tot + r + δ := by dsimp only [x₀, y₀, r₁, r₂, y']; omega
  set a := dropSeqIter (n.drop x₀) c
  set b := dropSeqIter (m.drop y₀) (k - c)
  have hp1_eq : p1 = a.drop r₁ := by
    dsimp only [a]
    rw [hp1, ← dropSeqIter_drop_comm hn.2.2, ← dropSeqIter_drop_comm hn.2.2 (x := x₀), List.drop_drop]
    congr 2; dsimp only [x₀, r₁]; omega
  have hp2_eq : p2 = b.drop r₂ := by
    dsimp only [b]
    rw [hp2, ← dropSeqIter_drop_comm hm.2.2, ← dropSeqIter_drop_comm hm.2.2 (x := y₀), List.drop_drop]
    congr 2; dsimp only [x₀, y₀, r₂, y']; omega
  have hr₁_lt : r₁ < a.length := by
    by_contra hge; push Not at hge
    exact hne1 (by rw [hp1_eq, List.drop_eq_nil_iff]; omega)
  have hr₂_lt : r₂ < b.length := by
    by_contra hge; push Not at hge
    exact hne2 (by rw [hp2_eq, List.drop_eq_nil_iff]; omega)
  have hq_mem : (a, b) ∈ dkFam n m d k :=
    mem_dkFam_iff.mpr ⟨⟨List.length_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le r₁) hr₁_lt),
      List.length_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le r₂) hr₂_lt)⟩,
      x₀, c, min_le_right _ _, hc, rfl, rfl⟩
  have hqa : IsValidSeq a := (isValidFam_dkFam hn hm d k (a, b) hq_mem).1
  have hqb : IsValidSeq b := (isValidFam_dkFam hn hm d k (a, b) hq_mem).2
  have hArr := hG (a, b) hq_mem
  subst hp1_eq; subst hp2_eq
  -- Helper when a subset `S_R ⊆ Ks.toFinset` already fits with `r₁ ≥ w(S_R)` and `r₂ ≥ w(Ks \ S_R)` (no split needed!):
  have hclose_nosplit : ∀ (S_R : Finset (Finset (Fin N))), S_R ⊆ Ks.toFinset →
      ∑ K ∈ S_R, K.card / 2 ≤ r₁ → ∑ K ∈ Ks.toFinset \ S_R, K.card / 2 ≤ r₂ →
      Arrows (deleteVertsEdges (delIntEdgesList G Ks) X)
        (starForestL (a.drop r₁)) (starForestL (b.drop r₂)) := by
    intro S_R hSR h1 h2
    have hsum_sp : ∑ K ∈ S_R, K.card / 2 + ∑ K ∈ Ks.toFinset \ S_R, K.card / 2 = w_tot := by
      rw [add_comm, Finset.sum_sdiff hSR, hsum_finset]
    set jR := min r (r₁ - ∑ K ∈ S_R, K.card / 2)
    obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq (s := X) (n := jR) (min_le_left _ _)
    have hXB_card : (X \ X_R).card = r - jR := by rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card]
    have ha_le : (∑ K ∈ S_R, K.card / 2) + X_R.card ≤ r₁ := by rw [hXR_card]; dsimp only [jR]; omega
    have hb_le : (∑ K ∈ Ks.toFinset \ S_R, K.card / 2) + (X \ X_R).card ≤ r₂ := by
      rw [hXB_card]; dsimp only [jR]; omega
    have hbase := arrows_of_comp_bipartition hqa hqb hArr Ks hdisj X S_R hSR X_R hXR_sub
      (by omega) (by omega)
    -- Monotonicity of `starForestL (a.drop _)` as drop increases!
    intro R_H hRH_le
    rcases hbase R_H hRH_le with hred | hblue
    · left
      have hcnt : ∀ x, 1 ≤ x → countGe (a.drop r₁) x ≤ countGe (a.drop ((∑ K ∈ S_R, K.card / 2) + X_R.card)) x := by
        intro x _
        have hdrop_eq : a.drop r₁ = (a.drop ((∑ K ∈ S_R, K.card / 2) + X_R.card)).drop
            (r₁ - ((∑ K ∈ S_R, K.card / 2) + X_R.card)) := by
          rw [List.drop_drop]; congr 1; omega
        rw [hdrop_eq]; exact List.Sublist.length_le ((List.drop_sublist _ _).filter _)
      exact starForestL_isContained_of_countGe_le (isValidSeq_drop hqa _ hr₁_lt)
        (isValidSeq_drop hqa _ (by omega)) hcnt hred
    · right
      have hcnt : ∀ x, 1 ≤ x → countGe (b.drop r₂) x ≤ countGe (b.drop ((∑ K ∈ Ks.toFinset \ S_R, K.card / 2) + (X \ X_R).card)) x := by
        intro x _
        have hdrop_eq : b.drop r₂ = (b.drop ((∑ K ∈ Ks.toFinset \ S_R, K.card / 2) + (X \ X_R).card)).drop
            (r₂ - ((∑ K ∈ Ks.toFinset \ S_R, K.card / 2) + (X \ X_R).card)) := by
          rw [List.drop_drop]; congr 1; omega
        rw [hdrop_eq]; exact List.Sublist.length_le ((List.drop_sublist _ _).filter _)
      exact starForestL_isContained_of_countGe_le (isValidSeq_drop hqb _ hr₂_lt)
        (isValidSeq_drop hqb _ (by omega)) hcnt hblue
  -- Now dispatch `hshift_d`!
  rcases hshift_d with hw1 | ⟨K₁, hK₁, h2w1, hw2⟩
  · rcases greedy_pack_split_one (fun K => K.card / 2) Ks.toFinset r₁ with hfit | ⟨S_R, hSR, K_star, hK_mem, h1, h2⟩
    · exact hclose_nosplit Ks.toFinset Subset.rfl hfit (by simp)
    · have hKstar : K_star ∈ Ks.toFinset := (Finset.mem_sdiff.mp hK_mem).1
      have hSR_er : S_R ⊆ Ks.toFinset.erase K_star := fun K hK =>
        Finset.mem_erase.mpr ⟨fun hEq => (Finset.mem_sdiff.mp hK_mem).2 (hEq ▸ hK), hSR hK⟩
      exact hclose_one hqa hqb hArr r₁ r₂ hr12 hr₁_lt hr₂_lt S_R K_star hKstar hSR_er h1 h2
        (hw1 K_star (List.mem_toFinset.mp hKstar))
  · have hK₁_mem : K₁ ∈ Ks.toFinset := List.mem_toFinset.mpr hK₁
    have hrest_sum : K₁.card / 2 + ∑ K ∈ Ks.toFinset.erase K₁, K.card / 2 = w_tot := by
      rw [Finset.add_sum_erase _ (fun K : Finset (Fin N) => K.card / 2) hK₁_mem, hsum_finset]
    by_cases hr1_ge : K₁.card / 2 ≤ r₁
    · rcases greedy_pack_split_one (fun K => K.card / 2) (Ks.toFinset.erase K₁) (r₁ - K₁.card / 2) with
        hfit | ⟨S₁, hS₁_sub, K_star, hK_mem, h1, h2⟩
      · exact hclose_nosplit Ks.toFinset Subset.rfl (by omega) (by simp)
      · have hKstar_er := (Finset.mem_sdiff.mp hK_mem).1
        have hKstar : K_star ∈ Ks.toFinset := Finset.mem_of_mem_erase hKstar_er
        have hKstar_ne : K_star ≠ K₁ := Finset.ne_of_mem_erase hKstar_er
        have hK1_not : K₁ ∉ S₁ := fun h => Finset.notMem_erase K₁ _ (hS₁_sub h)
        have hSR_er : insert K₁ S₁ ⊆ Ks.toFinset.erase K_star := Finset.insert_subset
          (Finset.mem_erase.mpr ⟨hKstar_ne.symm, hK₁_mem⟩)
          (fun K hK => Finset.mem_erase.mpr ⟨fun hEq => (Finset.mem_sdiff.mp hK_mem).2 (hEq ▸ hK),
            Finset.mem_of_mem_erase (hS₁_sub hK)⟩)
        refine hclose_one hqa hqb hArr r₁ r₂ hr12 hr₁_lt hr₂_lt (insert K₁ S₁) K_star hKstar hSR_er ?_ ?_
          (hw2 K_star (List.mem_toFinset.mp hKstar) hKstar_ne)
        · rw [Finset.sum_insert hK1_not]; omega
        · rw [Finset.sum_insert hK1_not]; omega
    · have hr2_ge : K₁.card / 2 ≤ r₂ := by omega
      rcases greedy_pack_split_one (fun K => K.card / 2) (Ks.toFinset.erase K₁) (r₂ - K₁.card / 2) with
        hfit | ⟨S₂, hS₂_sub, K_star, hK_mem, h1, h2⟩
      · exact hclose_nosplit ∅ (Finset.empty_subset _) (by simp) (by simpa [hsum_finset] using (by omega : w_tot ≤ r₂))
      · have hKstar_er := (Finset.mem_sdiff.mp hK_mem).1
        have hKstar : K_star ∈ Ks.toFinset := Finset.mem_of_mem_erase hKstar_er
        have hKstar_ne : K_star ≠ K₁ := Finset.ne_of_mem_erase hKstar_er
        have hK1_not : K₁ ∉ S₂ := fun h => Finset.notMem_erase K₁ _ (hS₂_sub h)
        have hSB_er : insert K₁ S₂ ⊆ Ks.toFinset.erase K_star := Finset.insert_subset
          (Finset.mem_erase.mpr ⟨hKstar_ne.symm, hK₁_mem⟩)
          (fun K hK => Finset.mem_erase.mpr ⟨fun hEq => (Finset.mem_sdiff.mp hK_mem).2 (hEq ▸ hK),
            Finset.mem_of_mem_erase (hS₂_sub hK)⟩)
        -- Symmetric: call `hclose_one` on swapped `(b, a)`!
        refine arrows_symm (hclose_one hqb hqa (arrows_symm hArr) r₂ r₁ (by omega) hr₂_lt hr₁_lt
          (insert K₁ S₂) K_star hKstar hSB_er ?_ ?_
          (hw2 K_star (List.mem_toFinset.mp hKstar) hKstar_ne))
        · rw [Finset.sum_insert hK1_not]; omega
        · rw [Finset.sum_insert hK1_not]; omega

/-- **Branch I `δ`-Shift IH Bound**:
Whenever `hshift_d` holds for `(Ks, X, δ)` with `1 ≤ w_tot + X.card + δ`:
`D * (w_tot + X.card) + e_const + (targetLFam F - ∑_{h=1}^{D+1} min(W_h(F), w_tot + X.card + δ)) ≤ G.edgeSet.ncard`! -/
lemma shift_delta_ih_bound {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (X : Finset (Fin N)) (δ : ℕ)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hpos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card + δ)
    (hshift_d : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 3 * δ + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + δ + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 3 * δ + 1)) :
    let F := dkFam n m d k
    let w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
    let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    let Δ' := w_tot + X.card + δ
    D * (w_tot + X.card) + e_const + (targetLFam F - ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ') ≤
      G.edgeSet.ncard := by
  intro F w_tot e_const Δ'
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := lovasz_sum_half_eq Ks hcomp
  have hArrH : ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X) (dkFam n m (d + Δ') k) := by
    have h := shift_dkFam_plus_delta hn hm hG Ks hnd hdisj (fun K hK => (hcomp K hK).hodd) X δ hshift_d
    rw [hw_eq] at h; exact h
  have hL_shift := targetLFam_dkFam_shift hn hm d k Δ'
  rw [hell] at hL_shift
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ellFam F 2 = 0 := by simp [hemp, ellFam]
    dsimp only [F] at this; omega
  have hW1_pos : 1 ≤ layerW F 1 := by
    obtain ⟨p, hp⟩ := hFne
    have hF := isValidFam_dkFam hn hm d k
    have h1 := isValidSeq_length_pos (hF p hp).1
    have h2 := isValidSeq_length_pos (hF p hp).2
    have hlen : 1 ≤ lenFam F := by
      have : p.1.length + p.2.length - 1 ≤ lenFam F :=
        Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp
      omega
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by dsimp only [F]; omega⟩⟩
  have hmin1_pos : 1 ≤ ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ' := by
    have hmem : 1 ∈ Finset.Icc 1 (D + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle := Finset.single_le_sum (f := fun h => min (layerW F h) Δ') (fun _ _ => Nat.zero_le _) hmem
    dsimp only [Δ', w_tot] at hle ⊢; omega
  have hL_pos : 1 ≤ targetLFam F := by
    rw [targetLFam_eq_sum_layerW_D (isValidFam_dkFam hn hm d k) hell]
    have hmem : 1 ∈ Finset.Icc 1 (D + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    exact le_trans hW1_pos (Finset.single_le_sum (f := fun h => layerW F h) (fun _ _ => Nat.zero_le _) hmem)
  have hsum_add : (∑ h ∈ Finset.Icc 1 (D + 1), (layerW F h - Δ')) +
      (∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ') = targetLFam F := by
    rw [← Finset.sum_add_distrib, targetLFam_eq_sum_layerW_D (isValidFam_dkFam hn hm d k) hell]
    exact Finset.sum_congr rfl (fun h _ => by dsimp only [F]; omega)
  have hL_sub : targetLFam (dkFam n m (d + Δ') k) = targetLFam F - ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ' := by
    dsimp only [F, Δ'] at hL_shift hsum_add ⊢; omega
  have hlt : targetLFam (dkFam n m (d + Δ') k) < targetLFam F := by
    dsimp only [F, Δ'] at hL_sub hmin1_pos hL_pos ⊢; omega
  have hH_lb : targetLFam (dkFam n m (d + Δ') k) ≤ (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard :=
    hIH hn hm hArrH hlt
  have hDmul : D * (w_tot + X.card) = D * w_tot + D * X.card := Nat.mul_add D w_tot X.card
  dsimp only [F, w_tot, e_const, Δ'] at hL_sub hH_lb hDmul ⊢
  omega

/-! ### Part 6: Generalized Exact Degree-`D` Hitting & Even-Even `tauK` Lower Bound -/

/-- **Even-Even `tauAB ≤ tauK` Lemma**:
`tauAB H (2 * p) (2 * q) ≤ tauK H (2 * p + 2 * q)` for EVERY graph `H`! -/
lemma tauAB_even_even_le_tauK {N : ℕ} (H : SimpleGraph (Fin N)) (p q : ℕ) :
    tauAB H (2 * p) (2 * q) ≤ tauK H (2 * p + 2 * q) := by
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB H (2 * p + 2 * q) 0
  unfold tauK
  rw [← hUcard]
  have hdeg : ∀ v : Fin N, (deleteVertsEdges H U).degree v ≤ 2 * p + 2 * q :=
    (hasABColoring_zero_iff (deleteVertsEdges H U) (2 * p + 2 * q)).mp hUcol
  exact tauAB_le_of_coloring (hasABColoring_even_even (deleteVertsEdges H U) p q hdeg)

/-- **Generalized Unconditional Exact `K_{1, D}` Hitting Lemma** (for ANY `LovaszComp G D α β`!):
Identical proof to `exact_hitting_deg_D_uncond`, which uses ONLY `hb_le` and `hdeg_G`! -/
theorem exact_hitting_deg_D_general {N D α β : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hBq : 1 ≤ countGe b D)
    (Ks : List (Finset (Fin N)))
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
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
        have hcK : (fQ ⟨K, hL K (List.mem_cons_self ..)⟩).card = domNumOn G K := hfQ_card _
        have hih := ihL (fun C hC => hL C (List.mem_cons_of_mem _ hC))
        rw [List.map_cons, List.sum_cons]; omega
    exact haux Ks (fun _ h => h)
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
  obtain ⟨Q_R, hQR_sub, hQR_card⟩ :=
    Finset.exists_subset_card_eq (show min Q_tot.card (a.length - 1) ≤ Q_tot.card from min_le_left _ _)
  let Q_B := Q_tot \ Q_R
  have hQB_card : Q_B.card = Q_tot.card - Q_R.card := Finset.card_sdiff_of_subset hQR_sub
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
  · have hle := ge_stars_le_cover_card ⊥ R (Q_R ∪ X_R) a 1 (fun v => by simp) le_rfl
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
  · set U_B := X_B ∪ Q_B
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
          have hu_in_G : u ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).mpr hadj
          have hu_not_B₀ : u ∉ B₀.neighborFinset v := by
            intro hmem
            have hB := (mem_neighborFinset _ _ _).mp hmem
            have hv_notQB : v ∉ Q_B := fun h => hvU (Finset.mem_union_right _ h)
            have hu_notQB : u ∉ Q_B := fun h => hB.2.2 (Finset.mem_union_right _ h)
            rcases hQ with hvQ | huQ
            · have hvQR : v ∈ Q_R := by by_contra hnot; exact hv_notQB (Finset.mem_sdiff.mpr ⟨hvQ, hnot⟩)
              exact hB.1.2 (Or.inl ⟨hadj, hnot_rem, Or.inl hvQR⟩)
            · have huQR : u ∈ Q_R := by by_contra hnot; exact hu_notQB (Finset.mem_sdiff.mpr ⟨huQ, hnot⟩)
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

/-! ### Part 7: Odd-`D` Half-`b = 1` Hitting-Set Upper Bound (`tauAB_le_odd_D_half_b1`) -/

/-- **Odd-`D` Half-`b = 1` `tauAB` Upper Bound**:
When `Odd D`, `Odd α`, `Even β`, `α + β = D`, `Ks` are pairwise disjoint `LovaszComp G D α β`,
and `H := deleteVertsEdges (delIntEdgesList G Ks) X` has `Δ(H) ≤ D - 1`:
using `hasABColoring_even_even` (`(α - 1, β)`-coloring on `H'`, giving +1 spare Red slot at every vertex)
and parity of `R_K.degree u_K ≤ α - 1` on every `b = 1` component `K`, we only need to delete vertices
outside `⋃ Ks` that hit `≥ 2` distinct `b = 1` bridges, yielding:
`tauAB G α β ≤ X.card + (Ks.map (fun K => if bdryDef G D K = 1 then 0 else bdryDef G D K)).sum + (Ks.filter (fun K => bdryDef G D K = 1)).length / 2`! -/
theorem tauAB_le_odd_D_half_b1 {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    (hD_odd : Odd D) (hα_odd : Odd α) (hβ_ev : Even β) (hsum : α + β = D)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1) :
    tauAB G α β ≤ X.card +
      (Ks.map (fun K => if bdryDef G D K = 1 then 0 else bdryDef G D K)).sum +
      (Ks.filter (fun K => bdryDef G D K = 1)).length / 2 := by
  set G_rem := delIntEdgesList G Ks
  have hpw_disj : ∀ K₁ ∈ Ks, ∀ K₂ ∈ Ks, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
    have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
        ∀ K₁ ∈ L, ∀ K₂ ∈ L, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
      intro L; induction L with
      | nil => intro _ _ h; cases h
      | cons A L' ihL =>
        intro hP K₁ h₁ K₂ h₂ hne
        rw [List.pairwise_cons] at hP
        rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
        · exact absurd rfl hne
        · exact hP.1 K₂ h₂'
        · exact (hP.1 K₁ h₁').symm
        · exact ihL hP.2 K₁ h₁' K₂ h₂' hne
    exact haux Ks hdisj
  have hGrem_deg : ∀ K ∈ Ks, ∀ v ∈ K, G_rem.degree v = D - degIn G K v := by
    intro K hK v hv
    have hKcomp := hcomp K hK
    have hsp := delIntEdges_degree_inside G K v hv
    rw [hKcomp.hdeg_G v hv] at hsp
    have hnb : G_rem.neighborFinset v = (delIntEdges G K).neighborFinset v := by
      ext w; simp only [mem_neighborFinset, delIntEdges_adj]
      constructor
      · intro hw
        refine ⟨delIntEdgesList_le G Ks hw, fun ⟨_, hwK⟩ => ?_⟩
        have haux : ∀ L : List (Finset (Fin N)), K ∈ L → ∀ (H : SimpleGraph (Fin N)), ¬ (delIntEdgesList H L).Adj v w := by
          intro L hKL; induction L with
          | nil => simp at hKL
          | cons K' L' ihL =>
            intro H; rcases List.mem_cons.mp hKL with rfl | hmem
            · intro h1; exact ((delIntEdges_adj H K v w).mp (delIntEdgesList_le (delIntEdges H K) L' h1)).2 ⟨hv, hwK⟩
            · exact ihL hmem (delIntEdges H K')
        exact haux Ks hK G hw
      · rintro ⟨hGvw, hnotK⟩
        have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
            (∀ K' ∈ L, K' ≠ K → v ∉ K') → ∀ (H : SimpleGraph (Fin N)), H.Adj v w → (delIntEdgesList H L).Adj v w := by
          intro L; induction L with
          | nil => intro _ _ H hH; exact hH
          | cons K' L' ihL =>
            intro hpd hnot H hH
            refine ihL (List.pairwise_cons.mp hpd).2 (fun K'' hK'' => hnot K'' (List.mem_cons_of_mem _ hK'')) (delIntEdges H K') ?_
            rw [delIntEdges_adj]
            refine ⟨hH, fun ⟨hv', hw'⟩ => ?_⟩
            by_cases hEq : K' = K
            · subst hEq; exact hnotK ⟨hv', hw'⟩
            · exact hnot K' (List.mem_cons_self ..) hEq hv'
        exact haux Ks hdisj (fun K' hK' hne hv' =>
          Finset.disjoint_left.mp (hpw_disj K hK K' hK' hne.symm) hv hv') G hGvw
    rw [← G_rem.card_neighborFinset_eq_degree, hnb, (delIntEdges G K).card_neighborFinset_eq_degree]
    omega
  -- Every `K ∈ Ks` has `bdryDef G D K ≥ 1` (since `Odd D` and `(D - b) % 2 = 0`), so `inducedOn G K` is `(α, β)`-colorable!
  have hb_pos : ∀ K ∈ Ks, 1 ≤ bdryDef G D K := fun K hK => by
    have hpar := (hcomp K hK).hb_par
    rcases hD_odd with ⟨r, hr⟩; omega
  have hex_RK : ∀ K : {K // K ∈ Ks}, ∃ R_K : SimpleGraph (Fin N),
      R_K ≤ inducedOn G K.1 ∧
      (∀ v : Fin N, R_K.degree v ≤ α) ∧
      (∀ v : Fin N, (inducedOn G K.1 \ R_K).degree v ≤ β) := fun K => by
    obtain ⟨R_K, h1, h2, h3⟩ := (hcomp K.1 K.2).hcol_bpos (hb_pos K.1 K.2)
    exact ⟨R_K, h1, fun v => h2 v, fun v => h3 v⟩
  choose fR hfR_le hfR_deg hfB_deg using hex_RK
  -- Parity lemma for any `b = 1` component `K`: unique boundary vertex `u_K` has `(fR K).degree u_K ≤ α - 1`!
  have hpar_b1 : ∀ (K : {K // K ∈ Ks}), bdryDef G D K.1 = 1 →
      ∃ u₀ ∈ K.1, G_rem.degree u₀ = 1 ∧ (∀ v ∈ K.1, v ≠ u₀ → G_rem.degree v = 0) ∧
        (fR K).degree u₀ ≤ α - 1 := by
    intro K hb1
    have hKc := hcomp K.1 K.2
    have hex_u : ∃ u₀ ∈ K.1, 1 ≤ G_rem.degree u₀ := by
      by_contra hno; push Not at hno
      have h0 : bdryDef G D K.1 = 0 := by
        unfold bdryDef
        refine Finset.sum_eq_zero (fun v hv => ?_)
        have := hGrem_deg K.1 K.2 v hv; have := hno v hv; omega
      omega
    obtain ⟨u₀, hu₀K, hu₀pos⟩ := hex_u
    have hsum_deg : ∑ v ∈ K.1, G_rem.degree v = 1 := by
      rw [Finset.sum_congr rfl (fun v hv => hGrem_deg K.1 K.2 v hv)]; exact hb1
    have hsplit := Finset.add_sum_erase K.1 (fun v => G_rem.degree v) hu₀K
    have hu₀1 : G_rem.degree u₀ = 1 := by omega
    have hrest0 : ∀ v ∈ K.1, v ≠ u₀ → G_rem.degree v = 0 := fun v hv hne => by
      have hsum0 : ∑ w ∈ K.1.erase u₀, G_rem.degree w = 0 := by omega
      exact Finset.sum_eq_zero_iff.mp hsum0 v (Finset.mem_erase.mpr ⟨hne, hv⟩)
    -- Every `v ∈ K.1 \ {u₀}` has `(inducedOn G K.1).degree v = D`, hence `(fR K).degree v = α`!
    have hind_deg : ∀ v ∈ K.1, (inducedOn G K.1).degree v = degIn G K.1 v := fun v hv => by
      rw [← (inducedOn G K.1).card_neighborFinset_eq_degree]; unfold degIn
      congr 1; ext w; simp only [mem_neighborFinset, inducedOn_adj, Finset.mem_filter, hv, true_and]
    have hdeg_split : ∀ v : Fin N, (fR K).degree v + (inducedOn G K.1 \ fR K).degree v = (inducedOn G K.1).degree v := fun v => by
      have hdisj_nb : Disjoint ((fR K).neighborFinset v) ((inducedOn G K.1 \ fR K).neighborFinset v) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        rw [mem_neighborFinset] at h1 h2; exact h2.2 h1
      have hun : (fR K).neighborFinset v ∪ (inducedOn G K.1 \ fR K).neighborFinset v = (inducedOn G K.1).neighborFinset v := by
        ext w; simp only [Finset.mem_union, mem_neighborFinset, sdiff_adj]
        exact ⟨fun h => h.elim (fun h1 => hfR_le K h1) (fun h2 => h2.1),
               fun h => by by_cases hr : (fR K).Adj v w; exact Or.inl hr; exact Or.inr ⟨h, hr⟩⟩
      rw [← (fR K).card_neighborFinset_eq_degree, ← (inducedOn G K.1 \ fR K).card_neighborFinset_eq_degree,
          ← (inducedOn G K.1).card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint hdisj_nb, hun]
    have hother_α : ∀ v ∈ K.1.erase u₀, (fR K).degree v = α := fun v hv => by
      have hvK := Finset.mem_of_mem_erase hv
      have hne := Finset.ne_of_mem_erase hv
      have h0 := hrest0 v hvK hne
      have hdG := hGrem_deg K.1 K.2 v hvK
      have hdle : degIn G K.1 v ≤ D := by
        rw [← hKc.hdeg_G v hvK, ← G.card_neighborFinset_eq_degree]; unfold degIn
        exact Finset.card_le_card (fun w hw => (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2)
      have hD_v : (inducedOn G K.1).degree v = D := by rw [hind_deg v hvK]; omega
      have hsp := hdeg_split v
      have hR := hfR_deg K v; have hB := hfB_deg K v; omega
    -- Handshaking on `fR K`: `∑ v ∈ K.1, (fR K).degree v` is even!
    have heven_tot : Even (∑ v ∈ K.1, (fR K).degree v) := by
      have hhand := (fR K).sum_degrees_eq_twice_card_edges
      have hout : ∀ v : Fin N, v ∉ K.1 → (fR K).degree v = 0 := fun v hv => by
        rw [← (fR K).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; exact hv (hfR_le K ((mem_neighborFinset _ _ _).mp hw)).1
      have heq : ∑ v ∈ K.1, (fR K).degree v = ∑ v : Fin N, (fR K).degree v :=
        Finset.sum_subset (Finset.subset_univ K.1) (fun v _ hv => hout v hv)
      rw [heq, hhand]; exact ⟨(fR K).edgeFinset.card, by ring⟩
    have hsum_er : ∑ v ∈ K.1.erase u₀, (fR K).degree v = (K.1.erase u₀).card * α := by
      rw [Finset.sum_congr rfl hother_α, Finset.sum_const, smul_eq_mul]
    have hcard_er_ev : Even (K.1.erase u₀).card := by
      rw [Finset.card_erase_of_mem hu₀K]
      rcases hKc.hodd with ⟨w, hw⟩; exact ⟨w, by omega⟩
    have hspR := Finset.add_sum_erase K.1 (fun v => (fR K).degree v) hu₀K
    rw [hsum_er] at hspR
    have hu₀_le : (fR K).degree u₀ ≤ α - 1 := by
      rcases heven_tot with ⟨m1, hm1⟩
      rcases hcard_er_ev with ⟨m2, hm2⟩
      rcases hα_odd with ⟨a0, ha0⟩
      have hR := hfR_deg K u₀
      have hmul : (K.1.erase u₀).card * α = 2 * (m2 * α) := by rw [hm2]; ring
      omega
    exact ⟨u₀, hu₀K, hu₀1, hrest0, hu₀_le⟩
  -- Partition `Ks.toFinset` into `Ks1` (`b = 1`) and `KsBig` (`b ≠ 1`)!
  set Ks1 : Finset (Finset (Fin N)) := Ks.toFinset.filter (fun K => bdryDef G D K = 1)
  set KsBig : Finset (Finset (Fin N)) := Ks.toFinset.filter (fun K => bdryDef G D K ≠ 1)
  have hKs1_card : Ks1.card = (Ks.filter (fun K => bdryDef G D K = 1)).length := by
    have hnd_flt : (Ks.filter (fun K => decide (bdryDef G D K = 1))).Nodup := hnd.filter _
    have hto : (Ks.filter (fun K => decide (bdryDef G D K = 1))).toFinset = Ks1 := by
      ext K; simp [Ks1, List.mem_toFinset]
    rw [← hto, List.toFinset_card_of_nodup hnd_flt]
  let U_big : Finset (Fin N) := KsBig.biUnion (fun K => K.filter (fun v => 1 ≤ G_rem.degree v))
  have hUbig_card : U_big.card ≤ (Ks.map (fun K => if bdryDef G D K = 1 then 0 else bdryDef G D K)).sum := by
    calc U_big.card ≤ ∑ K ∈ KsBig, (K.filter (fun v => 1 ≤ G_rem.degree v)).card := Finset.card_biUnion_le
      _ ≤ ∑ K ∈ KsBig, bdryDef G D K := Finset.sum_le_sum (fun K hK => by
          have hKm : K ∈ Ks := List.mem_toFinset.mp (Finset.mem_filter.mp hK).1
          calc (K.filter (fun v => 1 ≤ G_rem.degree v)).card
              = ∑ _v ∈ K.filter (fun v => 1 ≤ G_rem.degree v), 1 := by simp
            _ ≤ ∑ v ∈ K.filter (fun v => 1 ≤ G_rem.degree v), G_rem.degree v :=
                Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
            _ ≤ ∑ v ∈ K, G_rem.degree v := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = bdryDef G D K := Finset.sum_congr rfl (fun v hv => hGrem_deg K hKm v hv))
      _ = ∑ K ∈ Ks.toFinset, (if bdryDef G D K = 1 then 0 else bdryDef G D K) := by
          dsimp only [KsBig]; rw [Finset.sum_filter]
          exact Finset.sum_congr rfl (fun K _ => by by_cases h : bdryDef G D K = 1 <;> simp [h])
      _ = (Ks.map (fun K => if bdryDef G D K = 1 then 0 else bdryDef G D K)).sum := List.sum_toFinset _ hnd
  -- Choose the unique boundary vertex `fu K` for every `K ∈ Ks1`!
  have hex_u1 : ∀ K : {K // K ∈ Ks1}, ∃ u₀ ∈ K.1, G_rem.degree u₀ = 1 ∧
      (∀ v ∈ K.1, v ≠ u₀ → G_rem.degree v = 0) ∧
      (fR ⟨K.1, List.mem_toFinset.mp (Finset.mem_filter.mp K.2).1⟩).degree u₀ ≤ α - 1 := fun K =>
    hpar_b1 ⟨K.1, List.mem_toFinset.mp (Finset.mem_filter.mp K.2).1⟩ (Finset.mem_filter.mp K.2).2
  choose fu hfu_mem hfu_deg1 hfu_rest0 hfu_Rle using hex_u1
  let U1_verts : Finset (Fin N) := Ks1.attach.image fu
  have hU1_card : U1_verts.card ≤ Ks1.card := by
    calc U1_verts.card ≤ Ks1.attach.card := Finset.card_image_le
      _ = Ks1.card := Finset.card_attach
  -- `H' := deleteVertsEdges G_rem (X ∪ U_big)` has `Δ(H') ≤ D - 1 = (α - 1) + β`, both even!
  set H' := deleteVertsEdges G_rem (X ∪ U_big)
  have hH'_deg : ∀ v : Fin N, H'.degree v ≤ 2 * ((α - 1) / 2) + 2 * (β / 2) := fun v => by
    have hle : H' ≤ deleteVertsEdges G_rem X := fun x y h =>
      ⟨h.1, fun hx => h.2.1 (Finset.mem_union_left _ hx), fun hy => h.2.2 (Finset.mem_union_left _ hy)⟩
    have hdeg1 : H'.degree v ≤ (deleteVertsEdges G_rem X).degree v := by
      rw [← H'.card_neighborFinset_eq_degree, ← (deleteVertsEdges G_rem X).card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun w hw => (mem_neighborFinset _ _ _).mpr (hle ((mem_neighborFinset _ _ _).mp hw)))
    have hdeg2 := hHdeg v
    rcases hα_odd with ⟨a0, ha0⟩; rcases hβ_ev with ⟨b0, hb0⟩; omega
  obtain ⟨R₀, hR₀_le, hR₀_deg, hB₀_deg⟩ := hasABColoring_even_even H' ((α - 1) / 2) (β / 2) hH'_deg
  have hR₀_deg' : ∀ v : Fin N, R₀.degree v ≤ α - 1 := fun v => by
    have := hR₀_deg v; rcases hα_odd with ⟨a0, ha0⟩; omega
  have hB₀_deg' : ∀ v : Fin N, (H' \ R₀).degree v ≤ β := fun v => by
    have := hB₀_deg v; rcases hβ_ev with ⟨b0, hb0⟩; omega
  set V_K : Finset (Fin N) := Ks.toFinset.biUnion id
  let Y_multi : Finset (Fin N) :=
    (Finset.univ \ V_K).filter (fun y => 2 ≤ (U1_verts.filter (fun u => H'.Adj u y)).card)
  have hY_card : Y_multi.card ≤ Ks1.card / 2 := by
    have h2 : 2 * Y_multi.card ≤ U1_verts.card := by
      calc 2 * Y_multi.card = ∑ _y ∈ Y_multi, 2 := by simp [mul_comm]
        _ ≤ ∑ y ∈ Y_multi, (U1_verts.filter (fun u => H'.Adj u y)).card :=
            Finset.sum_le_sum (fun y hy => (Finset.mem_filter.mp hy).2)
        _ = ∑ y ∈ Y_multi, ∑ u ∈ U1_verts, if H'.Adj u y then 1 else 0 := by
            simp_rw [Finset.card_filter]
        _ = ∑ u ∈ U1_verts, ∑ y ∈ Y_multi, if H'.Adj u y then 1 else 0 := Finset.sum_comm
        _ = ∑ u ∈ U1_verts, (Y_multi.filter (fun y => H'.Adj u y)).card := by
            simp_rw [Finset.card_filter]
        _ ≤ ∑ _u ∈ U1_verts, 1 := Finset.sum_le_sum (fun u hu => by
            rcases Finset.mem_image.mp hu with ⟨K, _, rfl⟩
            have hsub : Y_multi.filter (fun y => H'.Adj (fu K) y) ⊆ G_rem.neighborFinset (fu K) := fun y hy =>
              (mem_neighborFinset _ _ _).mpr ((Finset.mem_filter.mp hy).2).1
            have hc := Finset.card_le_card hsub
            rw [G_rem.card_neighborFinset_eq_degree, hfu_deg1 K] at hc; exact hc)
        _ = U1_verts.card := by simp
    omega
  -- Final hitting set `U := X ∪ U_big ∪ Y_multi`!
  set U := X ∪ U_big ∪ Y_multi
  have hU_card : U.card ≤ X.card +
      (Ks.map (fun K => if bdryDef G D K = 1 then 0 else bdryDef G D K)).sum +
      (Ks.filter (fun K => bdryDef G D K = 1)).length / 2 := by
    have h1 : U.card ≤ (X ∪ U_big).card + Y_multi.card := Finset.card_union_le (X ∪ U_big) Y_multi
    have h2 : (X ∪ U_big).card ≤ X.card + U_big.card := Finset.card_union_le X U_big
    rw [hKs1_card] at hY_card
    omega
  set G' := deleteVertsEdges G U
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G'.Adj x y ∧
        ((H'.Adj x y ∧ (R₀.Adj x y ∨ x ∈ U1_verts ∨ y ∈ U1_verts)) ∨
          (∃ (K : {K // K ∈ Ks}), (fR K).Adj x y))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.imp
        (fun ⟨ha, hb⟩ => ⟨ha.symm, hb.elim (fun r => Or.inl r.symm) (fun h => Or.inr h.symm)⟩)
        (fun ⟨K, hK⟩ => ⟨K, hK.symm⟩)⟩⟩
      loopless := ⟨fun x ⟨h1, _⟩ => G'.loopless.irrefl x h1⟩ }
  have hRle : R ≤ G' := fun _ _ h => h.1
  have hno_Grem_non_u1 : ∀ K ∈ Ks, ∀ v ∈ K, v ∉ U → v ∉ U1_verts → ∀ w : Fin N, ¬ G_rem.Adj v w := by
    intro K hK v hv hvU hvU1 w hadj
    by_cases hb1 : bdryDef G D K = 1
    · have hK1 : K ∈ Ks1 := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hK, hb1⟩
      have hne : v ≠ fu ⟨K, hK1⟩ := fun h => hvU1 (h ▸ Finset.mem_image.mpr ⟨⟨K, hK1⟩, Finset.mem_attach _ _, rfl⟩)
      have h0 := hfu_rest0 ⟨K, hK1⟩ v hv hne
      have hpos : 0 < G_rem.degree v := by
        rw [← G_rem.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hadj⟩
      omega
    · have hKbig : K ∈ KsBig := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hK, hb1⟩
      have hpos : 1 ≤ G_rem.degree v := by
        rw [← G_rem.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hadj⟩
      have hvUbig : v ∈ U_big := Finset.mem_biUnion.mpr ⟨K, hKbig, Finset.mem_filter.mpr ⟨hv, hpos⟩⟩
      exact hvU (Finset.mem_union_left _ (Finset.mem_union_right _ hvUbig))
  have hcol : HasABColoring G' α β := by
    refine ⟨R, hRle, fun v => ?_, fun v => ?_⟩
    · by_cases hvU : v ∈ U
      · have h0 : R.degree v = 0 := by
          rw [← R.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; exact ((mem_neighborFinset _ _ _).mp hw).1.2.1 hvU
        omega
      · by_cases hvK : ∃ K ∈ Ks, v ∈ K
        · obtain ⟨K, hK, hvK⟩ := hvK
          by_cases hvU1 : v ∈ U1_verts
          · -- `v = fu K'` for unique `K' ∈ Ks1`, which must equal `K`!
            rcases Finset.mem_image.mp hvU1 with ⟨K', _, rfl⟩
            have hK'm : K'.1 ∈ Ks := List.mem_toFinset.mp (Finset.mem_filter.mp K'.2).1
            have hEq : K'.1 = K := by
              by_contra hne
              exact Finset.disjoint_left.mp (hpw_disj K hK K'.1 hK'm (Ne.symm hne)) hvK (hfu_mem K')
            have hsub : R.neighborFinset (fu K') ⊆
                (fR ⟨K'.1, hK'm⟩).neighborFinset (fu K') ∪ G_rem.neighborFinset (fu K') := fun w hw => by
              rw [Finset.mem_union, mem_neighborFinset, mem_neighborFinset]
              rw [mem_neighborFinset] at hw
              rcases hw.2 with ⟨hH', _⟩ | ⟨K'', hRK''⟩
              · exact Or.inr hH'.1
              · left
                have hEq2 : K'' = ⟨K'.1, hK'm⟩ := Subtype.ext (by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hpw_disj K'.1 hK'm K''.1 K''.2 (Ne.symm hne))
                    (hfu_mem K') (hfR_le K'' hRK'').1)
                rw [← hEq2]; exact hRK''
            have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
            rw [R.card_neighborFinset_eq_degree, (fR ⟨K'.1, hK'm⟩).card_neighborFinset_eq_degree,
                G_rem.card_neighborFinset_eq_degree, hfu_deg1 K'] at hc
            have hRle' := hfu_Rle K'
            have hα1 : 1 ≤ α := by rcases hα_odd with ⟨a0, ha0⟩; omega
            omega
          · have hsub : R.neighborFinset v ⊆ (fR ⟨K, hK⟩).neighborFinset v := fun w hw => by
              rw [mem_neighborFinset] at hw ⊢
              rcases hw.2 with ⟨hH', _⟩ | ⟨K', hRK'⟩
              · exact absurd hH'.1 (hno_Grem_non_u1 K hK v hvK hvU hvU1 w)
              · have hEq : K' = ⟨K, hK⟩ := Subtype.ext (by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hpw_disj K hK K'.1 K'.2 (Ne.symm hne)) hvK (hfR_le K' hRK').1)
                rw [← hEq]; exact hRK'
            calc R.degree v = (R.neighborFinset v).card := (R.card_neighborFinset_eq_degree v).symm
              _ ≤ ((fR ⟨K, hK⟩).neighborFinset v).card := Finset.card_le_card hsub
              _ = (fR ⟨K, hK⟩).degree v := (fR ⟨K, hK⟩).card_neighborFinset_eq_degree v
              _ ≤ α := hfR_deg ⟨K, hK⟩ v
        · push Not at hvK
          have hv_notVK : v ∉ V_K := fun hv => by
            rcases Finset.mem_biUnion.mp hv with ⟨K, hK, hvK'⟩
            exact hvK K (List.mem_toFinset.mp hK) hvK'
          have hv_notU1 : v ∉ U1_verts := fun h => by
            rcases Finset.mem_image.mp h with ⟨K', _, rfl⟩
            exact hvK K'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp K'.2).1) (hfu_mem K')
          have hv_notY : v ∉ Y_multi := fun h => hvU (Finset.mem_union_right _ h)
          have hle1 : (U1_verts.filter (fun u => H'.Adj u v)).card ≤ 1 := by
            by_contra hgt; push Not at hgt
            exact hv_notY (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_notVK⟩, by omega⟩)
          have hsub : R.neighborFinset v ⊆ R₀.neighborFinset v ∪ U1_verts.filter (fun u => H'.Adj u v) := fun w hw => by
            rw [Finset.mem_union, mem_neighborFinset, Finset.mem_filter]
            rw [mem_neighborFinset] at hw
            rcases hw.2 with ⟨hH', hor⟩ | ⟨K', hRK'⟩
            · rcases hor with hR0 | hv1 | hw1
              · exact Or.inl hR0
              · exact absurd hv1 hv_notU1
              · exact Or.inr ⟨hw1, hH'.symm⟩
            · exact absurd (hfR_le K' hRK').1 (hvK K'.1 K'.2)
          have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          rw [R.card_neighborFinset_eq_degree, R₀.card_neighborFinset_eq_degree] at hc
          have hR0v := hR₀_deg' v
          have hα1 : 1 ≤ α := by rcases hα_odd with ⟨a0, ha0⟩; omega
          omega
    · by_cases hvU : v ∈ U
      · have h0 : (G' \ R).degree v = 0 := by
          rw [← (G' \ R).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; exact ((mem_neighborFinset _ _ _).mp hw).1.2.1 hvU
        omega
      · by_cases hvK : ∃ K ∈ Ks, v ∈ K
        · obtain ⟨K, hK, hvK⟩ := hvK
          have hsub : (G' \ R).neighborFinset v ⊆ (inducedOn G K \ fR ⟨K, hK⟩).neighborFinset v := fun w hw => by
            rw [mem_neighborFinset] at hw ⊢
            have hGvw : G.Adj v w := hw.1.1
            have hnot_rem : ¬ G_rem.Adj v w := by
              intro hrem
              by_cases hvU1 : v ∈ U1_verts
              · have hH' : H'.Adj v w :=
                  ⟨hrem, fun h => hvU (Finset.mem_union_left _ h), fun h => hw.1.2.2 (Finset.mem_union_left _ h)⟩
                exact hw.2 ⟨hw.1, Or.inl ⟨hH', Or.inr (Or.inl hvU1)⟩⟩
              · exact hno_Grem_non_u1 K hK v hvK hvU hvU1 w hrem
            obtain ⟨_, K', hK', hvK', hwK'⟩ := adj_sdiff_delIntEdgesList ⟨hGvw, hnot_rem⟩
            have hEq : K' = K := by
              by_contra hne; exact Finset.disjoint_left.mp (hpw_disj K hK K' hK' (Ne.symm hne)) hvK hvK'
            rw [hEq] at hvK' hwK'
            exact ⟨⟨hvK', hwK', hGvw⟩, fun hRK => hw.2 ⟨hw.1, Or.inr ⟨⟨K, hK⟩, hRK⟩⟩⟩
          calc (G' \ R).degree v = ((G' \ R).neighborFinset v).card := ((G' \ R).card_neighborFinset_eq_degree v).symm
            _ ≤ ((inducedOn G K \ fR ⟨K, hK⟩).neighborFinset v).card := Finset.card_le_card hsub
            _ = (inducedOn G K \ fR ⟨K, hK⟩).degree v := (inducedOn G K \ fR ⟨K, hK⟩).card_neighborFinset_eq_degree v
            _ ≤ β := hfB_deg ⟨K, hK⟩ v
        · push Not at hvK
          have hsub : (G' \ R).neighborFinset v ⊆ (H' \ R₀).neighborFinset v := fun w hw => by
            rw [mem_neighborFinset] at hw ⊢
            have hGvw : G.Adj v w := hw.1.1
            have hrem : G_rem.Adj v w := by
              by_contra hnot_rem
              obtain ⟨_, K', hK', hvK', _⟩ := adj_sdiff_delIntEdgesList ⟨hGvw, hnot_rem⟩
              exact hvK K' hK' hvK'
            have hH' : H'.Adj v w :=
              ⟨hrem, fun h => hvU (Finset.mem_union_left _ h), fun h => hw.1.2.2 (Finset.mem_union_left _ h)⟩
            exact ⟨hH', fun hR0 => hw.2 ⟨hw.1, Or.inl ⟨hH', Or.inl hR0⟩⟩⟩
          calc (G' \ R).degree v = ((G' \ R).neighborFinset v).card := ((G' \ R).card_neighborFinset_eq_degree v).symm
            _ ≤ ((H' \ R₀).neighborFinset v).card := Finset.card_le_card hsub
            _ = (H' \ R₀).degree v := (H' \ R₀).card_neighborFinset_eq_degree v
            _ ≤ β := hB₀_deg' v
  exact le_trans (tauAB_le_of_coloring hcol) hU_card

/-! ### Part 8: Branch I Closed-Form Subcase Theorems & WLOG Orientation -/

/-- **Branch I `δ`-Shift Closed-Form Theorem**:
Whenever `hshift_d` holds for `(Ks, X, δ)` AND `D * δ + layerW (dkFam n m d k) (D + 1) ≤ e_const`,
`shift_delta_ih_bound` immediately closes `targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard`! -/
theorem dkFam_step3_branch1_shift_delta {N D α β : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (X : Finset (Fin N)) (δ : ℕ)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hpos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card + δ)
    (hshift_d : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 3 * δ + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + δ + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 3 * δ + 1))
    (hmargin : D * δ + layerW (dkFam n m d k) (D + 1) ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum) :
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard := by
  have hsh := shift_delta_ih_bound hn hm hG hell hIH Ks hnd hdisj hcomp he_del X δ he_X hpos hshift_d
  dsimp only at hsh
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  have hsum_le := (sum_layerW_min_bounds (F := dkFam n m d k) (D := D) (Δ := Δ + δ) (by omega)).2
  have hmin_le : min (layerW (dkFam n m d k) (D + 1)) (Δ + δ) ≤ layerW (dkFam n m d k) (D + 1) :=
    min_le_left _ _
  have hDmul : D * (Δ + δ) = D * Δ + D * δ := Nat.mul_add D Δ δ
  omega

/-- **Mixed Branch I Shift Closure (when `W_{D+1}(F)` is achieved by a `(2, D)` pair, `b_tot = 0` or `W_D ≤ E_D`)**:
When `layerW F (D + 1) ≤ tauAB G 1 (D - 1)` holds directly (e.g. from a `(2, D)` pair achieving `W_{D+1}(F)`),
both `b'_tot = 0` Shift and `W_D ≤ E_D` Shift close in 5 lines WITHOUT requiring `hno_b1`! -/
theorem dkFam_step3_mixed_branch1_shift_b0 {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (hWtop : layerW (dkFam n m d k) (D + 1) ≤ tauAB G 1 (D - 1))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D 1 (D - 1) K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (htau_b0 : tauAB G 1 (D - 1) ≤ Ks.length)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hpos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hshift : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)) :
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard := by
  have hec_ge : Ks.length ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum :=
    (lovasz_e_const_bounds (by omega) Ks hcomp).1
  exact dkFam_step3_branch1_shift hD hn hm hG hell hIH Ks hnd hdisj hcomp he_del
    (by omega) X he_X hpos hshift

theorem dkFam_step3_mixed_branch1_shift_WD_le_ED {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (hWtop : layerW (dkFam n m d k) (D + 1) ≤ tauAB G 1 (D - 1))
    (a_M b_M : List ℕ) (hmem_M : (a_M, b_M) ∈ dkFam n m d k)
    (hBq : 1 ≤ countGe b_M D)
    (hWD_le : layerW (dkFam n m d k) D ≤ a_M.length + countGe b_M D - 1)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D 1 (D - 1) K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (husd : tauAB G 1 (D - 1) + 1 ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      ((Ks.map (fun K => (K.card - 1) / 2)).sum - (Ks.map (domNumOn G)).sum))
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hpos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hshift : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)) :
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard := by
  have hsh := shift_ih_bound hn hm hG hell hIH Ks hnd hdisj hcomp he_del X he_X hpos hshift
  dsimp only at hsh
  have ha_M := (isValidFam_dkFam hn hm d k (a_M, b_M) hmem_M).1
  have hhit : a_M.length + countGe b_M D - 1 ≤ X.card + (Ks.map (domNumOn G)).sum :=
    exact_hitting_deg_D_uncond (by omega) ha_M (hG (a_M, b_M) hmem_M) hBq Ks hcomp X hHdeg
  have hsum_le := (sum_layerW_min_bounds (F := dkFam n m d k) (D := D)
    (Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) (by omega)).1
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  have hmD : min (layerW (dkFam n m d k) D) Δ ≤ layerW (dkFam n m d k) D := min_le_left _ _
  have hmD1 : min (layerW (dkFam n m d k) (D + 1)) Δ ≤ layerW (dkFam n m d k) (D + 1) := min_le_left _ _
  have hDmul : D * Δ = (D - 1) * Δ + Δ := by
    have : (D - 1) + 1 = D := by omega
    conv_lhs => rw [← this, Nat.add_mul, one_mul]
  omega

/-- **WLOG Parity-Orientation Lemma for Branch I**:
Given `(a_star, b_star) ∈ dkFam n m d k` with `3 ≤ a_star[0]`, `3 ≤ b_star[0]`, `a_star[0] + b_star[0] = D + 2`,
either `(n, m)` or `(m, n)` provides oriented `(α, β)` with `Odd α`, `3 ≤ α`, `2 ≤ β`, `α + β = D`,
`¬ HasABColoring G α β`, and `hpar_orient` for `iterated_lovasz_extraction G D α β`! -/
lemma branch1_wlog_orient {N D : ℕ} (_hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (a_star b_star : List ℕ) (hmem_star : (a_star, b_star) ∈ dkFam n m d k)
    (ha_lo : 3 ≤ a_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).1))
    (hb_lo : 3 ≤ b_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).2))
    (hsum_star : a_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).1) +
      b_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).2) = D + 2) :
    ∃ (n' m' a' b' : List ℕ) (α β : ℕ),
      IsValidSeq n' ∧ IsValidSeq m' ∧
      ArrowsFam G (dkFam n' m' d k) ∧
      (∀ r, ellFam (dkFam n' m' d k) r = ellFam (dkFam n m d k) r) ∧
      lenFam (dkFam n' m' d k) = lenFam (dkFam n m d k) ∧
      targetLFam (dkFam n' m' d k) = targetLFam (dkFam n m d k) ∧
      (a', b') ∈ dkFam n' m' d k ∧
      Odd α ∧ 3 ≤ α ∧ 2 ≤ β ∧ α + β = D ∧
      (∀ h1 : 0 < a'.length, a'[0]'h1 = α + 1) ∧
      (∀ h2 : 0 < b'.length, b'[0]'h2 = β + 1) ∧
      ¬ HasABColoring G α β ∧
      ((Odd D → Odd α ∧ Even β) ∧ (Even D → Odd α ∧ Odd β ∧ α ≤ β)) ∧
      tauAB G α β = tauAB G
        (a_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).1) - 1)
        (b_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).2) - 1) := by
  have hv := isValidFam_dkFam hn hm d k (a_star, b_star) hmem_star
  set α₀ := a_star[0]'(isValidSeq_length_pos hv.1) - 1
  set β₀ := b_star[0]'(isValidSeq_length_pos hv.2) - 1
  have hsum0 : α₀ + β₀ = D := by dsimp only [α₀, β₀]; omega
  have hnoCol0 : ¬ HasABColoring G α₀ β₀ :=
    not_hasABColoring_of_arrows_heads hv.1 hv.2 (hG (a_star, b_star) hmem_star)
      (by dsimp only [α₀]; omega) (by dsimp only [β₀]; omega)
  have hnot_ee : ¬ (Even α₀ ∧ Even β₀) :=
    not_even_even_of_not_hasABColoring hsum0 hdeg hnoCol0
  have hswap_mem : (b_star, a_star) ∈ dkFam m n d k := by
    rw [dkFam_swap]
    exact Finset.mem_image.mpr ⟨(a_star, b_star), hmem_star, rfl⟩
  by_cases hD_odd : Odd D
  · by_cases hα_odd : Odd α₀
    · have hβ_ev : Even β₀ := by
        rcases hD_odd with ⟨r, hr⟩; rcases hα_odd with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
      have hα3 : 3 ≤ α₀ := by rcases hα_odd with ⟨s, hs⟩; dsimp only [α₀] at *; omega
      refine ⟨n, m, a_star, b_star, α₀, β₀, hn, hm, hG, fun _ => rfl, rfl, rfl, hmem_star,
        hα_odd, hα3, by dsimp only [β₀]; omega, hsum0, fun _ => by dsimp only [α₀]; omega,
        fun _ => by dsimp only [β₀]; omega, hnoCol0, ⟨fun _ => ⟨hα_odd, hβ_ev⟩,
          fun hEv => absurd hD_odd (Nat.not_odd_iff_even.mpr hEv)⟩, rfl⟩
    · have hα_ev : Even α₀ := Nat.not_odd_iff_even.mp hα_odd
      have hβ_odd : Odd β₀ := by
        rcases hD_odd with ⟨r, hr⟩; rcases hα_ev with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
      have hβ3 : 3 ≤ β₀ := by rcases hβ_odd with ⟨s, hs⟩; dsimp only [β₀] at *; omega
      refine ⟨m, n, b_star, a_star, β₀, α₀, hm, hn, arrowsFam_dkFam_swap n m d k hG,
        fun r => ellFam_dkFam_swap n m d k r, lenFam_dkFam_swap n m d k,
        targetLFam_dkFam_swap n m d k, hswap_mem, hβ_odd, hβ3, by dsimp only [α₀]; omega,
        by omega, fun _ => by dsimp only [β₀]; omega, fun _ => by dsimp only [α₀]; omega,
        fun h => hnoCol0 (hasABColoring_symm h),
        ⟨fun _ => ⟨hβ_odd, hα_ev⟩, fun hEv => absurd hD_odd (Nat.not_odd_iff_even.mpr hEv)⟩,
        tauAB_symm G β₀ α₀⟩
  · have hD_ev : Even D := Nat.not_odd_iff_even.mp hD_odd
    have hα_odd : Odd α₀ := by
      by_contra hnot; have hα_ev := Nat.not_odd_iff_even.mp hnot
      have hβ_ev : Even β₀ := by rcases hD_ev with ⟨r, hr⟩; rcases hα_ev with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
      exact hnot_ee ⟨hα_ev, hβ_ev⟩
    have hβ_odd : Odd β₀ := by
      rcases hD_ev with ⟨r, hr⟩; rcases hα_odd with ⟨s, hs⟩; exact ⟨r - s - 1, by omega⟩
    have hα3 : 3 ≤ α₀ := by rcases hα_odd with ⟨s, hs⟩; dsimp only [α₀] at *; omega
    have hβ3 : 3 ≤ β₀ := by rcases hβ_odd with ⟨s, hs⟩; dsimp only [β₀] at *; omega
    by_cases hle : α₀ ≤ β₀
    · refine ⟨n, m, a_star, b_star, α₀, β₀, hn, hm, hG, fun _ => rfl, rfl, rfl, hmem_star,
        hα_odd, hα3, by omega, hsum0, fun _ => by dsimp only [α₀]; omega,
        fun _ => by dsimp only [β₀]; omega, hnoCol0,
        ⟨fun hO => absurd hO hD_odd, fun _ => ⟨hα_odd, hβ_odd, hle⟩⟩, rfl⟩
    · refine ⟨m, n, b_star, a_star, β₀, α₀, hm, hn, arrowsFam_dkFam_swap n m d k hG,
        fun r => ellFam_dkFam_swap n m d k r, lenFam_dkFam_swap n m d k,
        targetLFam_dkFam_swap n m d k, hswap_mem, hβ_odd, hβ3, by omega,
        by omega, fun _ => by dsimp only [β₀]; omega, fun _ => by dsimp only [α₀]; omega,
        fun h => hnoCol0 (hasABColoring_symm h),
        ⟨fun hO => absurd hO hD_odd, fun _ => ⟨hβ_odd, hα_odd, by omega⟩⟩,
        tauAB_symm G β₀ α₀⟩

/-! ### Part 9: Unconditional Closed-Form `δ = 1` Regimes (`D = 5`, `Even D ≥ 6`, `Odd D ≥ 7`) & Pure Branch I Dispatcher -/

/-- **`D = 5` Pure Branch I `w_* ≤ 4, r = 0` Unconditional Closure**:
At `D = 5` (`α = 3, β = 2`), every `K ∈ Ks` has `b_K = 1`, `e_K = 2`, and `Ks.length ≥ 3`;
by `tauAB_le_odd_D_half_b1`, `layerW F 6 ≤ Ks.length / 2`, so `5 * 1 + layerW F 6 ≤ 2 * Ks.length = e_const`
for EVERY `Ks.length ≥ 3`! -/
theorem dkFam_step3_branch1_D5_w_le_4 {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = 6)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (hWtop : layerW (dkFam n m d k) 6 ≤ tauAB G 3 2)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G 5 3 2 K)
    (he_del : G.edgeSet.ncard = 5 * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (5 - bdryDef G 5 K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hlen3 : 3 ≤ Ks.length)
    (hHdeg : ∀ v : Fin N, (delIntEdgesList G Ks).degree v ≤ 4)
    (hshift1 : (∀ K ∈ Ks, K.card / 2 ≤ 4) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + 2 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ 4)) :
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard := by
  have hb1 : ∀ K ∈ Ks, bdryDef G 5 K = 1 := fun K hK => by
    have h1 := (hcomp K hK).hab_lt; have h2 := (hcomp K hK).hb_par; omega
  have hec_eq : (Ks.map (fun K => (5 - bdryDef G 5 K) / 2)).sum = 2 * Ks.length := by
    have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, bdryDef G 5 K = 1) →
        (L.map (fun K => (5 - bdryDef G 5 K) / 2)).sum = 2 * L.length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons K L ih =>
        intro hL
        have hK := hL K (List.mem_cons_self ..)
        have hih := ih (fun C hC => hL C (List.mem_cons_of_mem _ hC))
        simp only [List.map_cons, List.sum_cons, List.length_cons, hK]; omega
    exact haux Ks hb1
  have hflt_eq : (Ks.filter (fun K => decide (bdryDef G 5 K = 1))).length = Ks.length := by
    have : Ks.filter (fun K => decide (bdryDef G 5 K = 1)) = Ks :=
      List.filter_eq_self.mpr (fun K hK => by simp [hb1 K hK])
    rw [this]
  have hzero_eq : (Ks.map (fun K => if bdryDef G 5 K = 1 then 0 else bdryDef G 5 K)).sum = 0 := by
    have : Ks.map (fun K => if bdryDef G 5 K = 1 then 0 else bdryDef G 5 K) = List.replicate Ks.length 0 := by
      refine List.ext_getElem (by simp) (fun i hi _ => ?_)
      simp only [List.getElem_map, List.getElem_replicate]
      rw [if_pos (hb1 (Ks[i]'(by simpa using hi)) (List.getElem_mem _))]
    rw [this, List.sum_replicate, smul_zero]
  have hHdeg0 : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) ∅).degree v ≤ 5 - 1 := fun v => by
    exact le_trans (deleteVertsEdges_degree_le _ _ v) (hHdeg v)
  have htau := tauAB_le_odd_D_half_b1 (D := 5) (α := 3) (β := 2)
    ⟨2, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩ rfl Ks hnd hdisj hcomp ∅ hHdeg0
  rw [Finset.card_empty, zero_add, hzero_eq, zero_add] at htau
  have hflt_eq' : (Ks.filter (fun K => bdryDef G 5 K = 1)).length = Ks.length := by
    simpa using hflt_eq
  rw [hflt_eq'] at htau
  have he_X : 5 * (∅ : Finset (Fin N)).card + (deleteVertsEdges (delIntEdgesList G Ks) ∅).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard := by
    have hEq : deleteVertsEdges (delIntEdgesList G Ks) ∅ = delIntEdgesList G Ks := by ext x y; simp [deleteVertsEdges]
    rw [Finset.card_empty, mul_zero, zero_add, hEq]
  exact dkFam_step3_branch1_shift_delta (D := 5) le_rfl hn hm hG hell hIH Ks hnd hdisj hcomp he_del ∅ 1 he_X
    (by omega) (by simpa using hshift1) (by change 5 * 1 + layerW (dkFam n m d k) 6 ≤ _; omega)

/-- **Even-`D ≥ 6` (`b_tot = 0`, `3 ≤ Ks.length`) `δ = 1` Unconditional Closure**:
Since `e_const = (D / 2) * Ks.length` and `layerW F (D + 1) ≤ Ks.length`, for every `Ks.length ≥ 3`
we have `D + layerW F (D + 1) ≤ e_const`, closing immediately via `shift_delta_ih_bound`! -/
theorem dkFam_step3_branch1_even_b0_ge3 {N D α β : ℕ} (hD : 6 ≤ D) (hD_ev : Even D)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (hWtop : layerW (dkFam n m d k) (D + 1) ≤ tauAB G α β)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hb0 : (Ks.map (bdryDef G D)).sum = 0)
    (htau_b0 : tauAB G α β ≤ Ks.length)
    (hlen3 : 3 ≤ Ks.length)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hshift1 : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 4) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 2 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 4)) :
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard := by
  have hec_ge : (D / 2) * Ks.length ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum :=
    (lovasz_e_const_bounds (by omega) Ks hcomp).2 hb0
  have hmargin : D * 1 + layerW (dkFam n m d k) (D + 1) ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum := by
    rcases hD_ev with ⟨r, hr⟩
    have hr3 : 3 ≤ r := by omega
    have hD2 : D / 2 = r := by omega
    rw [hD2] at hec_ge
    have h1 : 3 * (r - 1) ≤ Ks.length * (r - 1) := Nat.mul_le_mul_right _ hlen3
    have h2 : Ks.length * (r - 1) + Ks.length = r * Ks.length := by
      have : r = (r - 1) + 1 := by omega
      conv_rhs => rw [this, add_mul, one_mul, mul_comm]
    omega
  exact dkFam_step3_branch1_shift_delta (by omega) hn hm hG hell hIH Ks hnd hdisj hcomp he_del X 1 he_X
    (by omega) (by simpa using hshift1) hmargin

/-- **Odd-`D ≥ 7` (`b_i = 1`, `3 ≤ Ks.length`, `r = 0`) `δ = 1` Unconditional Closure**:
For `Odd D ≥ 7` with `b_i = 1` for all `K ∈ Ks` (automatic at `D = 7, 9`), `e_const = ((D - 1) / 2) * Ks.length`
and `layerW F (D + 1) ≤ Ks.length / 2`, so `D + layerW F (D + 1) ≤ e_const` for EVERY `Ks.length ≥ 3`! -/
theorem dkFam_step3_branch1_odd_b1_ge3 {N D α β : ℕ} (hD : 7 ≤ D) (hD_odd : Odd D)
    (hα_odd : Odd α) (hβ_ev : Even β) (hsum : α + β = D)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (hWtop : layerW (dkFam n m d k) (D + 1) ≤ tauAB G α β)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (hb1 : ∀ K ∈ Ks, bdryDef G D K = 1)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hlen3 : 3 ≤ Ks.length)
    (hHdeg : ∀ v : Fin N, (delIntEdgesList G Ks).degree v ≤ D - 1)
    (hshift1 : (∀ K ∈ Ks, K.card / 2 ≤ 4) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + 2 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ 4)) :
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard := by
  have hec_eq : (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum = ((D - 1) / 2) * Ks.length := by
    have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, bdryDef G D K = 1) →
        (L.map (fun K => (D - bdryDef G D K) / 2)).sum = ((D - 1) / 2) * L.length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons K L ih =>
        intro hL
        have hK := hL K (List.mem_cons_self ..)
        have hih := ih (fun C hC => hL C (List.mem_cons_of_mem _ hC))
        simp only [List.map_cons, List.sum_cons, List.length_cons, hK]
        have hmul : (D - 1) / 2 * (L.length + 1) = (D - 1) / 2 * L.length + (D - 1) / 2 := by ring
        omega
    exact haux Ks hb1
  have hflt_eq : (Ks.filter (fun K => bdryDef G D K = 1)).length = Ks.length := by
    have : Ks.filter (fun K => decide (bdryDef G D K = 1)) = Ks :=
      List.filter_eq_self.mpr (fun K hK => by simp [hb1 K hK])
    simpa using congrArg List.length this
  have hzero_eq : (Ks.map (fun K => if bdryDef G D K = 1 then 0 else bdryDef G D K)).sum = 0 := by
    have : Ks.map (fun K => if bdryDef G D K = 1 then 0 else bdryDef G D K) = List.replicate Ks.length 0 := by
      refine List.ext_getElem (by simp) (fun i hi _ => ?_)
      simp only [List.getElem_map, List.getElem_replicate]
      rw [if_pos (hb1 (Ks[i]'(by simpa using hi)) (List.getElem_mem _))]
    rw [this, List.sum_replicate, smul_zero]
  have hHdeg0 : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) ∅).degree v ≤ D - 1 := fun v =>
    le_trans (deleteVertsEdges_degree_le _ _ v) (hHdeg v)
  have htau := tauAB_le_odd_D_half_b1 hD_odd hα_odd hβ_ev hsum Ks hnd hdisj hcomp ∅ hHdeg0
  rw [Finset.card_empty, zero_add, hzero_eq, zero_add, hflt_eq] at htau
  have hmargin : D * 1 + layerW (dkFam n m d k) (D + 1) ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum := by
    rcases hD_odd with ⟨r, hr⟩
    have hr3 : 3 ≤ r := by omega
    have hD1 : (D - 1) / 2 = r := by omega
    rw [hD1] at hec_eq
    have h1 : 3 * (r - 1) ≤ Ks.length * (r - 1) := Nat.mul_le_mul_right _ hlen3
    have h2 : Ks.length * (r - 1) + Ks.length = r * Ks.length := by
      have : r = (r - 1) + 1 := by omega
      conv_rhs => rw [this, add_mul, one_mul, mul_comm]
    omega
  have he_X : D * (∅ : Finset (Fin N)).card + (deleteVertsEdges (delIntEdgesList G Ks) ∅).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard := by
    have hEq : deleteVertsEdges (delIntEdgesList G Ks) ∅ = delIntEdgesList G Ks := by ext x y; simp [deleteVertsEdges]
    rw [Finset.card_empty, mul_zero, zero_add, hEq]
  exact dkFam_step3_branch1_shift_delta (by omega) hn hm hG hell hIH Ks hnd hdisj hcomp he_del ∅ 1 he_X
    (by omega) (by simpa using hshift1) hmargin

/-- **Top-Layer Achieving Pair Extraction**:
When `ellFam F 2 = D + 1`, there exists `p_M ∈ F` achieving `layerW F (D + 1)` with
`p_M.1[0] + p_M.2[0] = D + 2` and `layerW F (D + 1) ≤ tauAB G (p_M.1[0] - 1) (p_M.2[0] - 1)`. -/
lemma exists_top_layer_achiever {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hG : ArrowsFam G F)
    (hell : ellFam F 2 = D + 1) :
    ∃ p ∈ F, ∃ (h1 : 0 < p.1.length) (h2 : 0 < p.2.length),
      p.1[0]'h1 + p.2[0]'h2 = D + 2 ∧
      layerW F (D + 1) = countGe p.1 (p.1[0]'h1) + countGe p.2 (p.2[0]'h2) - 1 ∧
      layerW F (D + 1) ≤ tauAB G (p.1[0]'h1 - 1) (p.2[0]'h2 - 1) := by
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ellFam F 2 = 0 := by simp [hemp, ellFam]
    omega
  obtain ⟨p, hpF, hpmax⟩ := Finset.exists_mem_eq_sup F hFne
    (fun q : List ℕ × List ℕ => layerW ({q} : Finset (List ℕ × List ℕ)) (D + 1))
  have hW_eq : layerW F (D + 1) = layerW ({p} : Finset (List ℕ × List ℕ)) (D + 1) := by
    rw [layerW_eq_sup_singleton hF (D + 1) (by omega)]; exact hpmax
  have hW_pos : 1 ≤ layerW F (D + 1) := by
    unfold layerW
    obtain ⟨q, hq⟩ := hFne
    have hq1 := isValidSeq_length_pos (hF q hq).1; have hq2 := isValidSeq_length_pos (hF q hq).2
    have hlen : 1 ≤ lenFam F := by
      have : q.1.length + q.2.length - 1 ≤ lenFam F :=
        Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1) hq
      omega
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩⟩
  have hp1 := (hF p hpF).1; have hp2 := (hF p hpF).2
  have h01 := isValidSeq_length_pos hp1; have h02 := isValidSeq_length_pos hp2
  obtain ⟨hhead1, hhead2⟩ := head_le_of_arrows_deg_le hp1 hp2 hdeg (hG p hpF)
  obtain ⟨u, v, hu1, hv1, huv, hAu, hBv, hWeq⟩ :=
    layerW_singleton_achieved hp1 hp2 (h := D + 1) (by omega) (by rw [← hW_eq]; exact hW_pos)
  have hu_le : u ≤ p.1[0]'h01 := by
    rw [countGe_eq_card_fin] at hAu
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hAu
    exact le_trans (Finset.mem_filter.mp hi).2
      (isValidSeq_antitone hp1 (show (⟨0, h01⟩ : Fin p.1.length) ≤ i from Nat.zero_le _))
  have hv_le : v ≤ p.2[0]'h02 := by
    rw [countGe_eq_card_fin] at hBv
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hBv
    exact le_trans (Finset.mem_filter.mp hj).2
      (isValidSeq_antitone hp2 (show (⟨0, h02⟩ : Fin p.2.length) ≤ j from Nat.zero_le _))
  have hsum_le : p.1[0]'h01 + p.2[0]'h02 - 1 ≤ D + 1 := by
    have h1 : p.1[0]'h01 + p.2[0]'h02 - 1 ≤ ellPair p.1 p.2 2 := by
      simpa [ellPair] using le_ell_of_add (n := fun i => p.1[i]) (m := fun j => p.2[j]) ⟨0, h01⟩ ⟨0, h02⟩ rfl
    have h2 : ellPair p.1 p.2 2 ≤ ellFam F 2 := Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 2) hpF
    omega
  have hu_eq : u = p.1[0]'h01 := by omega
  have hv_eq : v = p.2[0]'h02 := by omega
  subst hu_eq; subst hv_eq
  have htau := tauAB_ge_of_arrows (hG p hpF) hu1 hv1 hAu hBv
  exact ⟨p, hpF, h01, h02, by omega, hW_eq.trans hWeq, by rw [hW_eq, hWeq]; exact htau⟩

/-! ### Part 10: Generalized `t_deg`-Shift, Universal `D * δ ≤ Ks.length`, and `lenFam ≤ Δ` Closures -/

/-- **Generalized `t_deg`-Shift IH Bound (`1 ≤ t_deg ≤ D`, ANY `δ ≥ 0`)**:
Because `shift_dkFam_plus_delta` does NOT depend on the degree threshold `t_deg` used to extract `X`,
extracting `X` at ANY degree `t_deg ≤ D` (`t_deg * X.card + e(G_rem - X) ≤ e(G_rem)`) yields:
`D * w_tot + e_const + t_deg * X.card + (targetLFam F - ∑_{h=1}^{D+1} min(W_h(F), w_tot + X.card + δ)) ≤ e(G)`! -/
lemma shift_tdeg_ih_bound {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (t_deg : ℕ) (X : Finset (Fin N)) (δ : ℕ)
    (he_X : t_deg * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hpos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card + δ)
    (hshift_d : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 3 * δ + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + δ + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 3 * δ + 1)) :
    let F := dkFam n m d k
    let w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
    let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    let Δ' := w_tot + X.card + δ
    D * w_tot + e_const + t_deg * X.card +
      (targetLFam F - ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ') ≤ G.edgeSet.ncard := by
  intro F w_tot e_const Δ'
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := lovasz_sum_half_eq Ks hcomp
  have hArrH : ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X) (dkFam n m (d + Δ') k) := by
    have h := shift_dkFam_plus_delta hn hm hG Ks hnd hdisj (fun K hK => (hcomp K hK).hodd) X δ hshift_d
    rw [hw_eq] at h; exact h
  have hL_shift := targetLFam_dkFam_shift hn hm d k Δ'
  rw [hell] at hL_shift
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ellFam F 2 = 0 := by simp [hemp, ellFam]
    dsimp only [F] at this; omega
  have hW1_pos : 1 ≤ layerW F 1 := by
    obtain ⟨p, hp⟩ := hFne
    have hF := isValidFam_dkFam hn hm d k
    have h1 := isValidSeq_length_pos (hF p hp).1
    have h2 := isValidSeq_length_pos (hF p hp).2
    have hlen : 1 ≤ lenFam F := by
      have : p.1.length + p.2.length - 1 ≤ lenFam F :=
        Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp
      omega
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by dsimp only [F]; omega⟩⟩
  have hmin1_pos : 1 ≤ ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ' := by
    have hmem : 1 ∈ Finset.Icc 1 (D + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle := Finset.single_le_sum (f := fun h => min (layerW F h) Δ') (fun _ _ => Nat.zero_le _) hmem
    dsimp only [Δ', w_tot] at hle ⊢; omega
  have hL_pos : 1 ≤ targetLFam F := by
    rw [targetLFam_eq_sum_layerW_D (isValidFam_dkFam hn hm d k) hell]
    have hmem : 1 ∈ Finset.Icc 1 (D + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    exact le_trans hW1_pos (Finset.single_le_sum (f := fun h => layerW F h) (fun _ _ => Nat.zero_le _) hmem)
  have hsum_add : (∑ h ∈ Finset.Icc 1 (D + 1), (layerW F h - Δ')) +
      (∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ') = targetLFam F := by
    rw [← Finset.sum_add_distrib, targetLFam_eq_sum_layerW_D (isValidFam_dkFam hn hm d k) hell]
    exact Finset.sum_congr rfl (fun h _ => by dsimp only [F]; omega)
  have hL_sub : targetLFam (dkFam n m (d + Δ') k) = targetLFam F - ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ' := by
    dsimp only [F, Δ'] at hL_shift hsum_add ⊢; omega
  have hlt : targetLFam (dkFam n m (d + Δ') k) < targetLFam F := by
    dsimp only [F, Δ'] at hL_sub hmin1_pos hL_pos ⊢; omega
  have hH_lb : targetLFam (dkFam n m (d + Δ') k) ≤ (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard :=
    hIH hn hm hArrH hlt
  dsimp only [F, w_tot, e_const, Δ'] at hL_sub hH_lb ⊢
  omega

/-- **Closed-Form `t_deg`-Shift Corollary**:
Whenever `t_deg ≤ D` and `t_deg * δ + ∑ h ∈ Icc (t_deg + 1) (D + 1), layerW F h ≤ (D - t_deg) * w_tot + e_const`
with `hshift_d(Ks, X, δ)` for `X` extracted at degree `t_deg`, `targetLFam F ≤ G.edgeSet.ncard`! -/
theorem dkFam_step3_branch1_shift_tdeg {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (t_deg : ℕ) (ht_le : t_deg ≤ D) (X : Finset (Fin N)) (δ : ℕ)
    (he_X : t_deg * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hpos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card + δ)
    (hshift_d : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 3 * δ + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + δ + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 3 * δ + 1))
    (hmargin : t_deg * δ + ∑ h ∈ Finset.Icc (t_deg + 1) (D + 1), layerW (dkFam n m d k) h ≤
      (D - t_deg) * (Ks.map (fun K => (K.card - 1) / 2)).sum +
        (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum) :
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard := by
  have hsh := shift_tdeg_ih_bound hn hm hG hell hIH Ks hnd hdisj hcomp he_del t_deg X δ he_X hpos hshift_d
  dsimp only at hsh
  set F := dkFam n m d k
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set Δ' := w_tot + X.card + δ
  have hsplit : Finset.Icc 1 (D + 1) = Finset.Icc 1 t_deg ∪ Finset.Icc (t_deg + 1) (D + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_I : Disjoint (Finset.Icc 1 t_deg) (Finset.Icc (t_deg + 1) (D + 1)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hsum_bd : ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ' ≤
      t_deg * Δ' + ∑ h ∈ Finset.Icc (t_deg + 1) (D + 1), layerW F h := by
    rw [hsplit, Finset.sum_union hdisj_I]
    have h1 : ∑ h ∈ Finset.Icc 1 t_deg, min (layerW F h) Δ' ≤ t_deg * Δ' := by
      calc ∑ h ∈ Finset.Icc 1 t_deg, min (layerW F h) Δ'
          ≤ ∑ _h ∈ Finset.Icc 1 t_deg, Δ' := Finset.sum_le_sum (fun _ _ => min_le_right _ _)
        _ = t_deg * Δ' := by simp [Nat.card_Icc]
    have h2 : ∑ h ∈ Finset.Icc (t_deg + 1) (D + 1), min (layerW F h) Δ' ≤
        ∑ h ∈ Finset.Icc (t_deg + 1) (D + 1), layerW F h :=
      Finset.sum_le_sum (fun _ _ => min_le_left _ _)
    omega
  have hmul1 : t_deg * Δ' = t_deg * w_tot + t_deg * X.card + t_deg * δ := by
    dsimp only [Δ']; ring
  have hmul2 : (D - t_deg) * w_tot + t_deg * w_tot = D * w_tot := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ht_le]
  omega

/-- **Universal `D * δ ≤ Ks.length` Closure (ALL `D ≥ 5`, ALL `r ≥ 0`, ALL `b_i`)**:
Since `tauAB G α β + Ks.length ≤ e_const`, whenever `D * δ ≤ Ks.length` and `hshift_d(Ks, X, δ)` holds,
`dkFam_step3_branch1_shift_delta` closes immediately! -/
theorem dkFam_step3_branch1_delta_of_len_ge {N D α β : ℕ} (hD : 5 ≤ D) (hα : 3 ≤ α)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (hWtop : layerW (dkFam n m d k) (D + 1) ≤ tauAB G α β)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (hrem_col : HasABColoring (delIntEdgesList G Ks) α β)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (X : Finset (Fin N)) (δ : ℕ)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hpos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card + δ)
    (hshift_d : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 3 * δ + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + δ + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 3 * δ + 1))
    (hlen : D * δ ≤ Ks.length) :
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard := by
  have htau := tauAB_add_len_le_e_const_branch1 hD hα Ks hdisj hcomp hrem_col
  exact dkFam_step3_branch1_shift_delta hD hn hm hG hell hIH Ks hnd hdisj hcomp he_del X δ he_X hpos hshift_d
    (by omega)

/-- **`lenFam F ≤ w_tot + X.card` Instant Closure (Pure Branch I)**:
Since `layerW F h ≤ lenFam F` for all `h ∈ Icc 1 D` and `layerW F (D + 1) ≤ e_const`,
whenever `lenFam F ≤ w_tot + X.card`, `targetLFam F ≤ D * (w_tot + X.card) + e_const ≤ e(G)`! -/
theorem dkFam_step3_branch1_len_le_delta {N D α β : ℕ} (hD : 5 ≤ D) (hα : 3 ≤ α)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hWtop : layerW (dkFam n m d k) (D + 1) ≤ tauAB G α β)
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (hrem_col : HasABColoring (delIntEdgesList G Ks) α β)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hlen_le : lenFam (dkFam n m d k) ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) :
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard := by
  set F := dkFam n m d k
  have hF := isValidFam_dkFam hn hm d k
  rw [targetLFam_eq_sum_layerW_D hF hell]
  have hsplit : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : D + 1 ∉ Finset.Icc 1 D := by simp
  rw [hsplit, Finset.sum_insert hnot]
  have hWh_le : ∀ h, layerW F h ≤ lenFam F := fun h => by
    unfold layerW
    calc ((Finset.Icc 2 (lenFam F + 1)).filter (fun r => h ≤ ellFam F r)).card
        ≤ (Finset.Icc 2 (lenFam F + 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = lenFam F := by rw [Nat.card_Icc]; omega
  have hsum_D : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ D * lenFam F := by
    calc ∑ h ∈ Finset.Icc 1 D, layerW F h
        ≤ ∑ _h ∈ Finset.Icc 1 D, lenFam F := Finset.sum_le_sum (fun h _ => hWh_le h)
      _ = D * lenFam F := by simp [Nat.card_Icc]
  have htau := tauAB_add_len_le_e_const_branch1 hD hα Ks hdisj hcomp hrem_col
  have hmul1 : D * lenFam F ≤ D * ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) :=
    Nat.mul_le_mul_left D hlen_le
  have hmul2 : D * ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) =
      D * (Ks.map (fun K => (K.card - 1) / 2)).sum + D * X.card := Nat.mul_add D _ _
  dsimp only [F] at hsum_D hmul1 hWtop ⊢
  omega

lemma layerW_dkFam_swap (n m : List ℕ) (d k h : ℕ) :
    layerW (dkFam m n d k) h = layerW (dkFam n m d k) h := by
  unfold layerW
  rw [lenFam_dkFam_swap]
  congr 1; ext r
  simp only [Finset.mem_filter, ellFam_dkFam_swap]

/-! ### Part 11: Final Lemma B, `t_deg` Exact Hitting, and Pure Branch I Master Dispatcher -/

/-- **Final Lemma B (`dkFam_final_lemma_B`)**:
For ANY graph `G` with `ArrowsFam G (dkFam n m d k)` and `IH_dk (targetLFam (dkFam n m d k))`,
deleting a maximum matching `M` of size `matchingNum G` yields `G \ M → dkFam n m d (k + 1)`
and therefore `targetLFam F - (lenFam F - matchingNum G) ≤ G.edgeSet.ncard` unconditionally! -/
theorem dkFam_final_lemma_B {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hFne : (dkFam n m d k).Nonempty)
    (hG : ArrowsFam G (dkFam n m d k))
    (hIH : IH_dk (targetLFam (dkFam n m d k))) :
    targetLFam (dkFam n m d k) - (lenFam (dkFam n m d k) - matchingNum G) ≤ G.edgeSet.ncard := by
  obtain ⟨M, hMle, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum G
  have hF := isValidFam_dkFam hn hm d k
  have hArr' : ArrowsFam (G \ M) (dkFam n m d (k + 1)) := by
    rw [← step2Fam_dkFam d k]
    exact arrowsFam_deleteMatching_step2 hF hG hMle hMdeg
  have hstep2 := targetLFam_step2Fam hF hFne
  rw [step2Fam_dkFam d k] at hstep2
  have hGM_lb : targetLFam (dkFam n m d (k + 1)) ≤ (G \ M).edgeSet.ncard :=
    hIH hn hm hArr' hstep2.2
  have hsub : M.edgeFinset ⊆ G.edgeFinset := fun e he => by
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeFinset, mem_edgeSet] at he ⊢; exact hMle he
  have hsdiff_eq : (G \ M).edgeFinset = G.edgeFinset \ M.edgeFinset := by
    ext e; induction e using Sym2.ind with | _ x y =>
    simp only [mem_edgeFinset, mem_edgeSet, sdiff_adj, Finset.mem_sdiff]
  have hcard_add : (G \ M).edgeSet.ncard + M.edgeSet.ncard = G.edgeSet.ncard := by
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [← hsdiff_eq] at h
    rw [← Set.ncard_coe_finset, coe_edgeFinset, ← Set.ncard_coe_finset, coe_edgeFinset,
        ← Set.ncard_coe_finset, coe_edgeFinset] at h
    exact h
  omega

/-- **Exact `t_deg`-Hitting Lower Bound (`exact_hitting_tdeg_branch1`)**:
For ANY `t_deg ≥ 2`, ANY pairwise-disjoint odd-order `Ks`, and ANY `X_t` such that
`Δ(deleteVertsEdges (delIntEdgesList G Ks) X_t) ≤ t_deg - 1`:
if `G → (starForestL a, starForestL b)` and `1 ≤ countGe b t_deg`, then
`a.length + countGe b t_deg - 1 ≤ w_tot + X_t.card`!
(Zero domination needed and zero boundary loss: internal edges of `Ks` + `X_R` are colored Red,
while `H_t` and `X_B` are colored Blue, so every Blue `K_{1, t_deg}` hits `X_B`!) -/
theorem exact_hitting_tdeg_branch1 {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (t_deg : ℕ) (ht2 : 2 ≤ t_deg) (hBq : 1 ≤ countGe b t_deg)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    (hodd : ∀ K ∈ Ks, Odd K.card)
    (X_t : Finset (Fin N))
    (hHt_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X_t).degree v ≤ t_deg - 1) :
    a.length ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum ∨
      a.length + countGe b t_deg - 1 ≤
        (Ks.map (fun K => (K.card - 1) / 2)).sum + X_t.card := by
  classical
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set q := countGe b t_deg
  by_cases ha_le : a.length ≤ w_tot
  · exact Or.inl ha_le
  right
  by_contra hlt; push Not at hlt
  set rB := min X_t.card (q - 1)
  obtain ⟨X_B, hXB_sub, hXB_card⟩ := Finset.exists_subset_card_eq (s := X_t) (n := rB) (min_le_left _ _)
  set X_R := X_t \ X_B
  have hXR_card : X_R.card = X_t.card - rB := by rw [Finset.card_sdiff_of_subset hXB_sub, hXB_card]
  have hRed_cap : w_tot + X_R.card < a.length := by omega
  -- Color Red = internal edges of `Ks` OR edges hitting `X_R`!
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => G.Adj u v ∧
        ((∃ K ∈ Ks, u ∈ K ∧ v ∈ K) ∨ u ∈ X_R ∨ v ∈ X_R)
      symm := ⟨fun u v ⟨h, h2⟩ => ⟨h.symm, by
        rcases h2 with ⟨K, hK, hu, hv⟩ | hu | hv
        · exact Or.inl ⟨K, hK, hv, hu⟩
        · exact Or.inr (Or.inr hu)
        · exact Or.inr (Or.inl hv)⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩ }
  rcases hArr R (fun _ _ h => h.1) with hred | hblue
  · obtain ⟨cR⟩ := hred
    -- Red cannot contain `starForestL a`: every Red star either hits `X_R` or uses ≥ 2 vertices of some `K ∈ Ks`!
    -- Count Red stars via a vertex cover `X_R` + disjoint `K ∈ Ks` (`matchingNum R ≤ w_tot + X_R.card`).
    let idxXR : Finset (Fin a.length) := Finset.univ.filter (fun i =>
      ∃ l : Fin (a[i] + 1), cR ⟨i, l⟩ ∈ X_R)
    have hidxXR_le : idxXR.card ≤ X_R.card := by
      have hex : ∀ i ∈ idxXR, ∃ l : Fin (a[i] + 1), cR ⟨i, l⟩ ∈ X_R := fun i hi => (Finset.mem_filter.mp hi).2
      choose f hf using hex
      refine Finset.card_le_card_of_injOn (fun i => if hi : i ∈ idxXR then cR ⟨i, f i hi⟩ else cR ⟨i, 0⟩)
        (fun i hi => by
          dsimp only
          have hi' : i ∈ idxXR := Finset.mem_coe.mp hi
          rw [dif_pos hi']; exact Finset.mem_coe.mpr (hf i hi')) ?_
      intro i₁ hi₁ i₂ hi₂ heq
      dsimp only at heq
      have hi₁' : i₁ ∈ idxXR := Finset.mem_coe.mp hi₁
      have hi₂' : i₂ ∈ idxXR := Finset.mem_coe.mp hi₂
      rw [dif_pos hi₁', dif_pos hi₂'] at heq
      exact congrArg Sigma.fst (cR.injective heq)
    -- Every `i ∉ idxXR` has its edge `(⟨i, 0⟩, ⟨i, 1⟩)` inside some `K ∈ Ks`!
    let idxK : Finset (Fin N) → Finset (Fin a.length) := fun K =>
      (Finset.univ \ idxXR).filter (fun i =>
        cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, ⟨1, by have := isValidSeq_pos ha i; omega⟩⟩ ∈ K)
    have hcov : Finset.univ \ idxXR ⊆ Ks.toFinset.biUnion idxK := by
      intro i hi
      have hnotXR : i ∉ idxXR := (Finset.mem_sdiff.mp hi).2
      have h1 : 1 ≤ a[i] := isValidSeq_pos ha i
      have hadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, ⟨1, by omega⟩⟩) := cR.toHom.map_rel (by
        unfold starForestL; rw [starForest_adj]
        exact ⟨by intro h; have := congrArg (fun x : Σ j : Fin a.length, Fin (a[j] + 1) => x.2.val) h; simp at this,
          rfl, Or.inl rfl⟩)
      rcases hadj.2 with ⟨K, hK, hu, hv⟩ | hu | hv
      · exact Finset.mem_biUnion.mpr ⟨K, List.mem_toFinset.mpr hK, Finset.mem_filter.mpr ⟨hi, hu, hv⟩⟩
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hu⟩) hnotXR
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by omega⟩, hv⟩) hnotXR
    have hK_le : ∀ K ∈ Ks.toFinset, (idxK K).card ≤ (K.card - 1) / 2 := by
      intro K hK
      have hoddK := hodd K (List.mem_toFinset.mp hK)
      let pairs : Finset (Fin N) := (idxK K).biUnion (fun i =>
        {cR ⟨i, 0⟩, cR ⟨i, ⟨1, by have := isValidSeq_pos ha i; omega⟩⟩})
      have hpairs_sub : pairs ⊆ K := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
        have hmem := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_insert, Finset.mem_singleton] at hxi
        rcases hxi with rfl | rfl; exact hmem.1; exact hmem.2
      have hpairs_card : pairs.card = 2 * (idxK K).card := by
        dsimp only [pairs]
        rw [Finset.card_biUnion]
        · calc ∑ i ∈ idxK K, ({cR ⟨i, 0⟩, cR ⟨i, ⟨1, _⟩⟩} : Finset (Fin N)).card
              = ∑ _i ∈ idxK K, 2 := Finset.sum_congr rfl (fun i _ => Finset.card_pair (fun h => by
                  have := congrArg (fun x : Σ j : Fin a.length, Fin (a[j] + 1) => x.2.val) (cR.injective h)
                  simp at this))
            _ = 2 * (idxK K).card := by simp [Nat.mul_comm]
        · intro i₁ _ i₂ _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
          rw [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
            exact hne (congrArg Sigma.fst (cR.injective h))
      have hle := Finset.card_le_card hpairs_sub
      rw [hpairs_card] at hle
      rcases hoddK with ⟨w, hw⟩; omega
    have hrem_le : (Finset.univ \ idxXR).card ≤ w_tot := by
      calc (Finset.univ \ idxXR).card
          ≤ (Ks.toFinset.biUnion idxK).card := Finset.card_le_card hcov
        _ ≤ ∑ K ∈ Ks.toFinset, (idxK K).card := Finset.card_biUnion_le
        _ ≤ ∑ K ∈ Ks.toFinset, (K.card - 1) / 2 := Finset.sum_le_sum hK_le
        _ = w_tot := List.sum_toFinset _ hnd
    have htot : a.length = idxXR.card + (Finset.univ \ idxXR).card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ idxXR)
      rw [Finset.card_univ, Fintype.card_fin] at h; omega
    omega
  · obtain ⟨cB⟩ := hblue
    -- Blue cannot contain `starForestL b`: every Blue star of size `≥ t_deg` MUST contain a vertex of `X_B`!
    let bigB : Finset (Fin b.length) := Finset.univ.filter (fun j : Fin b.length => t_deg ≤ b[j])
    have hbigB_card : bigB.card = q := by rw [← countGe_eq_card_fin b t_deg]
    have hhits_XB : ∀ j ∈ bigB, ∃ l : Fin (b[j] + 1), cB ⟨j, l⟩ ∈ X_B := by
      intro j hj
      have hbj : t_deg ≤ b[j] := (Finset.mem_filter.mp hj).2
      by_contra hnone; push Not at hnone
      -- Then the center `v₀ := cB ⟨j, 0⟩` and all `b[j] ≥ t_deg` leaves `cB ⟨j, l⟩` are NOT in `X_B`!
      -- Moreover, none of them is in `X_R` (else the edge would be in `R`), so none is in `X_t`,
      -- and no edge is internal to any `K ∈ Ks` (else it would be in `R`)!
      -- Thus all `b[j]` leaves are neighbors of `v₀` in `deleteVertsEdges (delIntEdgesList G Ks) X_t`,
      -- contradicting `hHt_deg v₀ ≤ t_deg - 1`!
      let leaves : Finset (Fin N) :=
        (Finset.univ.filter (fun l : Fin (b[j] + 1) => l ≠ 0)).image (fun l => cB ⟨j, l⟩)
      have hleaves_sub : leaves ⊆ (deleteVertsEdges (delIntEdgesList G Ks) X_t).neighborFinset (cB ⟨j, 0⟩) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
        have hl0 : l ≠ 0 := (Finset.mem_filter.mp hl).2
        have hadj : (G \ R).Adj (cB ⟨j, 0⟩) (cB ⟨j, l⟩) := cB.toHom.map_rel (by
          unfold starForestL; rw [starForest_adj]
          exact ⟨fun h => hl0 (eq_of_heq (Sigma.ext_iff.mp h).2).symm, rfl, Or.inl rfl⟩)
        have hnotXR0 : cB ⟨j, 0⟩ ∉ X_R := fun h => hadj.2 ⟨hadj.1, Or.inr (Or.inl h)⟩
        have hnotXRl : cB ⟨j, l⟩ ∉ X_R := fun h => hadj.2 ⟨hadj.1, Or.inr (Or.inr h)⟩
        have hnotXt0 : cB ⟨j, 0⟩ ∉ X_t := fun h =>
          hnotXR0 (Finset.mem_sdiff.mpr ⟨h, hnone 0⟩)
        have hnotXtl : cB ⟨j, l⟩ ∉ X_t := fun h =>
          hnotXRl (Finset.mem_sdiff.mpr ⟨h, hnone l⟩)
        have hnotK : ∀ K ∈ Ks, ¬ (cB ⟨j, 0⟩ ∈ K ∧ cB ⟨j, l⟩ ∈ K) := fun K hK ⟨h1, h2⟩ =>
          hadj.2 ⟨hadj.1, Or.inl ⟨K, hK, h1, h2⟩⟩
        have hrem_adj : (delIntEdgesList G Ks).Adj (cB ⟨j, 0⟩) (cB ⟨j, l⟩) := by
          by_contra hnot
          obtain ⟨_, K, hK, h1, h2⟩ := adj_sdiff_delIntEdgesList ⟨hadj.1, hnot⟩
          exact hnotK K hK ⟨h1, h2⟩
        rw [mem_neighborFinset]
        exact ⟨hrem_adj, hnotXt0, hnotXtl⟩
      have hleaves_card : leaves.card = b[j] := by
        dsimp only [leaves]
        have hinj : Function.Injective (fun l : Fin (b[j] + 1) => cB ⟨j, l⟩) :=
          fun l₁ l₂ h => eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2
        rw [Finset.card_image_of_injective _ hinj]
        have h1 : (Finset.univ.filter (fun l : Fin (b[j] + 1) => l ≠ 0)) = Finset.univ.erase 0 := by
          ext l; simp [Finset.mem_erase]
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
      have hle := Finset.card_le_card hleaves_sub
      rw [hleaves_card, SimpleGraph.card_neighborFinset_eq_degree] at hle
      have := hHt_deg (cB ⟨j, 0⟩); omega
    choose g hg using hhits_XB
    have hq_le : bigB.card ≤ X_B.card := by
      refine Finset.card_le_card_of_injOn (fun j => if hj : j ∈ bigB then cB ⟨j, g j hj⟩ else cB ⟨j, 0⟩)
        (fun j hj => by
          dsimp only
          have hj' : j ∈ bigB := Finset.mem_coe.mp hj
          rw [dif_pos hj']; exact Finset.mem_coe.mpr (hg j hj')) ?_
      intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      have hj₁' : j₁ ∈ bigB := Finset.mem_coe.mp hj₁
      have hj₂' : j₂ ∈ bigB := Finset.mem_coe.mp hj₂
      rw [dif_pos hj₁', dif_pos hj₂'] at heq
      exact congrArg Sigma.fst (cB.injective heq)
    omega

/-- **Pure Branch I Master Dispatcher (`dkFam_step3_branch1_dispatch`)**:
Orients `(a_star, b_star)` via `branch1_wlog_orient` (preserving `hWtop_b1` via `layerW_dkFam_swap`
and `tauAB_symm`), runs `iterated_lovasz_extraction G D α β` and `greedy_deg_extract G_rem D`,
and closes ALL of:
1. `lenFam F ≤ w_tot + X.card` (`dkFam_step3_branch1_len_le_delta`),
2. `hshift(Ks, X)` (`dkFam_step3_branch1_shift`),
3. Any `δ ≥ 1` with `D * δ + W_{D+1} ≤ e_const` and `hshift_d(Ks, X, δ)` (`dkFam_step3_branch1_shift_delta`,
   including `D * δ ≤ Ks.length`, `D = 5`, `Even D ∧ b_tot = 0 ∧ Ks.length ≥ 3`, etc.),
4. Any `t_deg ≤ D` with `X_t` and `δ` satisfying the `t_deg`-Shift margin (`dkFam_step3_branch1_shift_tdeg`),
5. Any component/vertex split `(Ks_R, X_R)` whose IH bound reaches `targetLFam F` (`dkFam_comp_split_ih_bound`),

reducing Pure Branch I unconditionally to the single irreducible `¬ hshift` residual callback `hresid`
(which receives the full Lovász + greedy extraction state, `W_{D+1} + Ks.length ≤ e_const`,
`Final Lemma B`, and all negations of Regimes 1–5). -/
theorem dkFam_step3_branch1_dispatch {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hnu : matchingNum G ≤ lenFam (dkFam n m d k) - 1)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (a_star b_star : List ℕ) (hmem_star : (a_star, b_star) ∈ dkFam n m d k)
    (ha_lo : 3 ≤ a_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).1))
    (hb_lo : 3 ≤ b_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).2))
    (hsum_star : a_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).1) +
      b_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).2) = D + 2)
    (hWtop_b1 : layerW (dkFam n m d k) (D + 1) ≤
      tauAB G (a_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).1) - 1)
              (b_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).2) - 1))
    (hresid : ∀ {n' m' : List ℕ}, IsValidSeq n' → IsValidSeq m' →
      ArrowsFam G (dkFam n' m' d k) →
      ellFam (dkFam n' m' d k) 2 = D + 1 →
      matchingNum G ≤ lenFam (dkFam n' m' d k) - 1 →
      IH_dk (targetLFam (dkFam n' m' d k)) →
      ∀ {α β : ℕ}, Odd α → 3 ≤ α → 2 ≤ β → α + β = D →
      layerW (dkFam n' m' d k) (D + 1) ≤ tauAB G α β →
      ∀ (Ks : List (Finset (Fin N))), Ks.Nodup → Ks.Pairwise Disjoint →
      (∀ K ∈ Ks, LovaszComp G D α β K) →
      HasABColoring (delIntEdgesList G Ks) α β →
      G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
        (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard →
      (∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K) →
      ∀ (X : Finset (Fin N)),
      (∀ v ∈ X, D ≤ (delIntEdgesList G Ks).degree v) →
      (∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1) →
      D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
        (delIntEdgesList G Ks).edgeSet.ncard →
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < lenFam (dkFam n' m' d k) →
      layerW (dkFam n' m' d k) (D + 1) + Ks.length ≤
        (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum →
      ¬ ((∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
        (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
          ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)) →
      (∀ δ : ℕ, D * δ + layerW (dkFam n' m' d k) (D + 1) ≤
        (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum →
        ¬ ((∀ K ∈ Ks, K.card / 2 ≤ X.card + 3 * δ + 1) ∨
          (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + δ + 1 ∧
            ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 3 * δ + 1))) →
      (∀ (t_deg : ℕ), t_deg ≤ D → ∀ (X_t : Finset (Fin N)) (δ : ℕ),
        t_deg * X_t.card + (deleteVertsEdges (delIntEdgesList G Ks) X_t).edgeSet.ncard ≤
          (delIntEdgesList G Ks).edgeSet.ncard →
        1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X_t.card + δ →
        t_deg * δ + ∑ h ∈ Finset.Icc (t_deg + 1) (D + 1), layerW (dkFam n' m' d k) h ≤
          (D - t_deg) * (Ks.map (fun K => (K.card - 1) / 2)).sum +
            (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum →
        ¬ ((∀ K ∈ Ks, K.card / 2 ≤ X_t.card + 3 * δ + 1) ∨
          (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X_t.card + δ + 1 ∧
            ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X_t.card + 3 * δ + 1))) →
      targetLFam (dkFam n' m' d k) - (lenFam (dkFam n' m' d k) - matchingNum G) ≤ G.edgeSet.ncard →
      targetLFam (dkFam n' m' d k) ≤ G.edgeSet.ncard) :
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard := by
  classical
  -- Step 1: Orient `(a_star, b_star)` via `branch1_wlog_orient`!
  obtain ⟨n', m', a', b', α, β, hn', hm', hG', hell_eq, hlen_eq, hL_eq, hmem',
    hα_odd, hα3, hβ2, hsum, _, _, hnot_col, hpar_orient, htau_eq⟩ :=
    branch1_wlog_orient hD hn hm hG hdeg a_star b_star hmem_star ha_lo hb_lo hsum_star
  have hell' : ellFam (dkFam n' m' d k) 2 = D + 1 := (hell_eq 2).trans hell
  have hnu' : matchingNum G ≤ lenFam (dkFam n' m' d k) - 1 := by rw [hlen_eq]; exact hnu
  have hIH' : IH_dk (targetLFam (dkFam n' m' d k)) := by rw [hL_eq]; exact hIH
  have hlayerW_eq : layerW (dkFam n' m' d k) (D + 1) = layerW (dkFam n m d k) (D + 1) := by
    unfold layerW; rw [hlen_eq]; congr 1; ext r; simp only [Finset.mem_filter, hell_eq]
  have hWtop' : layerW (dkFam n' m' d k) (D + 1) ≤ tauAB G α β := by
    rw [hlayerW_eq, htau_eq]; exact hWtop_b1
  -- Step 2: Run `iterated_lovasz_extraction G D α β` and `greedy_deg_extract` at degree `D`!
  obtain ⟨Ks, hnd, hdisj, hKs_ne, hcomp, hrem_col, hrest⟩ :=
    iterated_lovasz_extraction G D α β (by omega) (by omega) (by omega) hsum hdeg hnot_col hpar_orient
  dsimp only at hrest
  obtain ⟨he_del, hGrem_deg, _, _, _, _, _⟩ := hrest
  obtain ⟨X, hH_deg, hX_deg, he_X⟩ := greedy_deg_extract (delIntEdgesList G Ks) D (by omega)
  have htau_len := tauAB_add_len_le_e_const_branch1 hD hα3 Ks hdisj hcomp hrem_col
  have hWtop_len : layerW (dkFam n' m' d k) (D + 1) + Ks.length ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum := by omega
  have hw_pos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    cases Ks with
    | nil => exact absurd rfl hKs_ne
    | cons K rest =>
      have hK := (branch1_lovaszComp_bounds hD hα3 (hcomp K (List.mem_cons_self ..))).2.2.2
      simp only [List.map_cons, List.sum_cons]; omega
  rw [← hL_eq]
  -- Regime 1: `lenFam F' ≤ w_tot + X.card`
  by_cases hlen_le : lenFam (dkFam n' m' d k) ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  · exact dkFam_step3_branch1_len_le_delta hD hα3 hn' hm' hell' hWtop' Ks hdisj hcomp hrem_col
      he_del X he_X hlen_le
  -- Regime 2: `hshift(Ks, X)`
  by_cases hsh : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)
  · exact dkFam_step3_branch1_shift hD hn' hm' hG' hell' hIH' Ks hnd hdisj hcomp he_del
      (by omega) X he_X (by omega) hsh
  -- Regime 3: Any `δ` with `D * δ + W_{D+1} ≤ e_const` and `hshift_d(Ks, X, δ)`
  by_cases hsh_d : ∃ δ : ℕ, D * δ + layerW (dkFam n' m' d k) (D + 1) ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum ∧
      ((∀ K ∈ Ks, K.card / 2 ≤ X.card + 3 * δ + 1) ∨
        (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + δ + 1 ∧
          ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 3 * δ + 1))
  · rcases hsh_d with ⟨δ, hmarg, hsd⟩
    exact dkFam_step3_branch1_shift_delta hD hn' hm' hG' hell' hIH' Ks hnd hdisj hcomp he_del
      X δ he_X (by omega) hsd hmarg
  -- Regime 4: Any `t_deg ≤ D` with `X_t` and `δ` satisfying the `t_deg`-Shift margin
  by_cases hsh_t : ∃ (t_deg : ℕ), t_deg ≤ D ∧ ∃ (X_t : Finset (Fin N)) (δ : ℕ),
      t_deg * X_t.card + (deleteVertsEdges (delIntEdgesList G Ks) X_t).edgeSet.ncard ≤
        (delIntEdgesList G Ks).edgeSet.ncard ∧
      1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X_t.card + δ ∧
      t_deg * δ + ∑ h ∈ Finset.Icc (t_deg + 1) (D + 1), layerW (dkFam n' m' d k) h ≤
        (D - t_deg) * (Ks.map (fun K => (K.card - 1) / 2)).sum +
          (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum ∧
      ((∀ K ∈ Ks, K.card / 2 ≤ X_t.card + 3 * δ + 1) ∨
        (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X_t.card + δ + 1 ∧
          ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X_t.card + 3 * δ + 1))
  · rcases hsh_t with ⟨t_deg, ht_le, X_t, δ, he_Xt, hpos_t, hmarg_t, hsd_t⟩
    exact dkFam_step3_branch1_shift_tdeg hn' hm' hG' hell' hIH' Ks hnd hdisj hcomp he_del
      t_deg ht_le X_t δ he_Xt hpos_t hsd_t hmarg_t
  -- Residual: hand off with `Final Lemma B` and all extracted invariants!
  have hFne' : (dkFam n' m' d k).Nonempty := ⟨(a', b'), hmem'⟩
  have hFLB := dkFam_final_lemma_B hn' hm' hFne' hG' hIH'
  have hlen_lt : (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < lenFam (dkFam n' m' d k) := by omega
  exact hresid hn' hm' hG' hell' hnu' hIH' hα_odd hα3 hβ2 hsum hWtop'
    Ks hnd hdisj hcomp hrem_col he_del hGrem_deg X hX_deg hH_deg he_X
    hlen_lt hWtop_len hsh
    (fun δ hm hs => hsh_d ⟨δ, hm, hs⟩)
    (fun t_deg ht_le X_t δ he_Xt hpos_t hmarg_t hsd_t =>
      hsh_t ⟨t_deg, ht_le, X_t, δ, he_Xt, hpos_t, hmarg_t, hsd_t⟩)
    hFLB

end Erdos561
