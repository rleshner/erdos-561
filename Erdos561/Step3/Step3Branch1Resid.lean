module

public import Erdos561.Step3.Step3Branch1
public import Erdos561.Step3.LayerBounds
public import Erdos561.Engine.MaxCut

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### Part 1: Lovász Sub-Threshold Colorability & 10-Line Max-Cut `tauAB` Bound -/

/-- A maximum degree below the sum of the two positive-total caps admits a coloring. -/
theorem hasABColoring_of_deg_le_pred {N α β : ℕ} {H : SimpleGraph (Fin N)}
    (hpos : 1 ≤ α + β) (hdeg : ∀ v : Fin N, H.degree v ≤ α + β - 1) :
    HasABColoring H α β :=
  hasABColoring_of_deg_lt_add (fun v => by have := hdeg v; omega)

/-- On an odd vertex set, deleting the smaller side of a maximum cut halves the degree bound. -/
theorem exists_max_cut_half {N D : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (hodd : Odd K.card) (hdegK : ∀ v ∈ K, degIn G K v ≤ D) :
    ∃ A ⊆ K, A.card ≤ (K.card - 1) / 2 ∧ ∀ v ∈ K \ A, degIn G (K \ A) v ≤ D / 2 := by
  obtain ⟨A, hA, hcard, hside⟩ := exists_maxCut_half_both G K
  obtain ⟨w, hw⟩ := hodd
  refine ⟨A, hA, by omega, fun v hv => ?_⟩
  obtain ⟨hvK, hvA⟩ := Finset.mem_sdiff.mp hv
  have h := hside v hvK
  rw [if_neg hvA] at h
  have := hdegK v hvK
  omega

/-- **Max-Cut `tauAB` Transfer Bound (`tauAB_le_Ks_max_cut`)**:
For any pairwise-disjoint `Ks` of `LovaszComp G D α β`, any `X_hi : Finset (Fin N)`, and any
`α', β'` with `D / 2 + 1 ≤ α' + β'`:
`tauAB G α' β' ≤ (Ks.map (fun K => (K.card - 1) / 2 + bdryDef G D K)).sum + X_hi.card + tauAB (deleteVertsEdges (delIntEdgesList G Ks) X_hi) α' β'`! -/
theorem tauAB_le_Ks_max_cut {N D α β α' β' : ℕ} {G : SimpleGraph (Fin N)}
    (hD_half : D / 2 + 1 ≤ α' + β')
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (X_hi : Finset (Fin N)) :
    tauAB G α' β' ≤
      (Ks.map (fun K => (K.card - 1) / 2 + bdryDef G D K)).sum + X_hi.card +
        tauAB (deleteVertsEdges (delIntEdgesList G Ks) X_hi) α' β' := by
  set G_rem := delIntEdgesList G Ks
  set H_t := deleteVertsEdges G_rem X_hi
  obtain ⟨U_H, hUH_col, hUH_card⟩ := exists_min_tauAB H_t α' β'
  -- For each `K ∈ Ks`, pick `A_K ⊆ K` (`|A_K| ≤ (K.card - 1) / 2`, `degIn G (K \ A_K) ≤ D / 2`),
  -- and let `B_K := K.filter (fun v => degIn G K v < D)` (`|B_K| ≤ bdryDef G D K`)!
  have hex_AK : ∀ K : {K // K ∈ Ks.toFinset},
      ∃ A ⊆ K.val, A.card ≤ (K.val.card - 1) / 2 ∧
        ∀ v ∈ K.val \ A, degIn G (K.val \ A) v ≤ D / 2 := fun ⟨K, hK⟩ => by
    have hc := hcomp K (List.mem_toFinset.mp hK)
    refine exists_max_cut_half G K hc.hodd (fun v hv => ?_)
    have hsub : K.filter (fun w => G.Adj v w) ⊆ G.neighborFinset v := fun w hw =>
      (mem_neighborFinset G v w).mpr (Finset.mem_filter.mp hw).2
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hc.hdeg_G v hv] at hle
    exact hle
  choose fA hfA_sub hfA_card hfA_deg using hex_AK
  let fB : {K // K ∈ Ks.toFinset} → Finset (Fin N) := fun ⟨K, _⟩ =>
    K.filter (fun v => degIn G K v < D)
  have hfB_card : ∀ K : {K // K ∈ Ks.toFinset}, (fB K).card ≤ bdryDef G D K.val := by
    intro ⟨K, hK⟩
    dsimp only [fB, bdryDef]
    calc (K.filter (fun v => degIn G K v < D)).card
        = ∑ _v ∈ K.filter (fun v => degIn G K v < D), 1 := by simp
      _ ≤ ∑ v ∈ K.filter (fun v => degIn G K v < D), (D - degIn G K v) :=
          Finset.sum_le_sum (fun v hv => by have := (Finset.mem_filter.mp hv).2; omega)
      _ ≤ ∑ v ∈ K, (D - degIn G K v) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  let U_Ks : Finset (Fin N) := Finset.univ.biUnion (fun K : {K // K ∈ Ks.toFinset} => fA K ∪ fB K)
  let U : Finset (Fin N) := U_Ks ∪ X_hi ∪ U_H
  -- Every vertex `v ∈ K \ (fA K ∪ fB K)` has NO edges in `G` outside `K`!
  have hno_ext : ∀ (K : {K // K ∈ Ks.toFinset}) (v : Fin N),
      v ∈ K.val → v ∉ fB K → ∀ w : Fin N, G.Adj v w → w ∈ K.val := by
    intro ⟨K, hK⟩ v hv hvB w hvw
    have hc := hcomp K (List.mem_toFinset.mp hK)
    have hgeD : D ≤ degIn G K v := by
      by_contra hlt; push Not at hlt
      exact hvB (Finset.mem_filter.mpr ⟨hv, hlt⟩)
    have hsub : K.filter (fun x => G.Adj v x) ⊆ G.neighborFinset v := fun x hx =>
      (mem_neighborFinset G v x).mpr (Finset.mem_filter.mp hx).2
    have hdeg_eq : (K.filter (fun x => G.Adj v x)).card = (G.neighborFinset v).card := by
      have h2 : G.degree v = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree v).symm
      have h3 := hc.hdeg_G v hv
      have h4 := Finset.card_le_card hsub
      change (K.filter (fun x => G.Adj v x)).card ≥ D at hgeD
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hdeg_eq.symm)
    have hw : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hvw
    rw [← heq] at hw
    exact (Finset.mem_filter.mp hw).1
  have hnot_adj_in : ∀ (L : List (Finset (Fin N))) (G₀ : SimpleGraph (Fin N)) (K : Finset (Fin N)),
      K ∈ L → ∀ u v, u ∈ K → v ∈ K → ¬ (delIntEdgesList G₀ L).Adj u v := by
    intro L; induction L with
    | nil => intro _ _ h; simp at h
    | cons C rest ih =>
      intro G₀ K hK u v hu hv hadj
      rcases List.mem_cons.mp hK with rfl | hrest
      · have h1 := delIntEdgesList_le (delIntEdges G₀ K) rest hadj
        exact h1.2 ⟨hu, hv, h1.1⟩
      · exact ih (delIntEdges G₀ C) K hrest u v hu hv hadj
  -- Show `HasABColoring (deleteVertsEdges G U) α' β'`!
  have hcol_GU : HasABColoring (deleteVertsEdges G U) α' β' := by
    rcases hUH_col with ⟨R_H, hRH_le, hRH_deg, hBH_deg⟩
    have hex_RK : ∀ K : {K // K ∈ Ks.toFinset},
        HasABColoring (inducedOn (deleteVertsEdges G U) K.val) α' β' := by
      intro K
      apply hasABColoring_of_deg_le_pred (by omega)
      intro v
      by_cases hv : v ∈ K.val \ fA K
      · have hsub : (inducedOn (deleteVertsEdges G U) K.val).neighborFinset v ⊆
            (K.val \ fA K).filter (fun w => G.Adj v w) := by
          intro w hw
          rw [mem_neighborFinset] at hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw.2.1, fun hwA => hw.2.2.2.2 ?_⟩, hw.2.2.1⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨K, Finset.mem_univ _, Finset.mem_union_left _ hwA⟩))
        have hle := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
        have h1 := hfA_deg K v hv
        change ((K.val \ fA K).filter (fun w => G.Adj v w)).card ≤ D / 2 at h1
        omega
      · have h0 : (inducedOn (deleteVertsEdges G U) K.val).degree v = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; rw [mem_neighborFinset] at hw
          have hvA : v ∈ fA K := by
            by_contra hnotA; exact hv (Finset.mem_sdiff.mpr ⟨hw.1, hnotA⟩)
          exact hw.2.2.2.1 (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨K, Finset.mem_univ _, Finset.mem_union_left _ hvA⟩)))
        omega
    choose fR hfR_le hfR_deg hfB_deg using hex_RK
    let R : SimpleGraph (Fin N) :=
      { Adj := fun u v => (R_H.Adj u v ∧ u ∉ U ∧ v ∉ U) ∨ ∃ K : {K // K ∈ Ks.toFinset}, (fR K).Adj u v
        symm := ⟨fun u v h => by
          rcases h with ⟨h1, hu, hv⟩ | ⟨K, h2⟩
          · exact Or.inl ⟨h1.symm, hv, hu⟩
          · exact Or.inr ⟨K, h2.symm⟩⟩
        loopless := ⟨fun u h => by
          rcases h with ⟨h1, _, _⟩ | ⟨K, h2⟩
          · exact R_H.loopless.irrefl u h1
          · exact (fR K).loopless.irrefl u h2⟩ }
    have hdisj_sides : ∀ (K : {K // K ∈ Ks.toFinset}) (v : Fin N),
        v ∈ K.val → v ∉ U → ∀ w : Fin N, ¬ (deleteVertsEdges H_t U_H).Adj v w := by
      intro K v hvK hvU w hvw
      have hvB : v ∉ fB K := fun h => hvU (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨K, Finset.mem_univ _, Finset.mem_union_right _ h⟩)))
      have hGadj : G.Adj v w := delIntEdgesList_le G Ks hvw.1.1
      have hwK : w ∈ K.val := hno_ext K v hvK hvB w hGadj
      exact hnot_adj_in Ks G K.val (List.mem_toFinset.mp K.2) v w hvK hwK hvw.1.1
    have hRle : R ≤ deleteVertsEdges G U := by
      intro u v h
      rcases h with ⟨h1, hu, hv⟩ | ⟨K, h2⟩
      · exact ⟨delIntEdgesList_le G Ks (hRH_le h1).1.1, hu, hv⟩
      · exact (hfR_le K h2).2.2
    have hK_uniq : ∀ (K₁ K₂ : {K // K ∈ Ks.toFinset}) (v : Fin N),
        v ∈ K₁.val → v ∈ K₂.val → K₁ = K₂ := by
      intro ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ v hv1 hv2
      apply Subtype.ext
      by_contra hne
      have hd : Disjoint K₁ K₂ := by
        have h1 := List.mem_toFinset.mp hK₁
        have h2 := List.mem_toFinset.mp hK₂
        have hall : ∀ (L : List (Finset (Fin N))), L.Pairwise Disjoint →
            ∀ A ∈ L, ∀ B ∈ L, A ≠ B → Disjoint A B := by
          intro L; induction L with
          | nil => intro _ _ h; simp at h
          | cons C rest ih =>
            intro hp A hA B hB hne'
            rcases List.pairwise_cons.mp hp with ⟨hC, hrest⟩
            rcases List.mem_cons.mp hA with rfl | hAr <;> rcases List.mem_cons.mp hB with rfl | hBr
            · exact absurd rfl hne'
            · exact hC B hBr
            · exact (hC A hAr).symm
            · exact ih hrest A hAr B hBr hne'
        exact hall Ks hdisj K₁ h1 K₂ h2 hne
      exact Finset.disjoint_left.mp hd hv1 hv2
    refine ⟨R, hRle, ?_, ?_⟩
    · intro _ v
      by_cases hvK : ∃ K : {K // K ∈ Ks.toFinset}, v ∈ K.val ∧ v ∉ U
      · rcases hvK with ⟨K, hvK, hvU⟩
        have hsub : R.neighborFinset v ⊆ (fR K).neighborFinset v := by
          intro w hw
          rw [mem_neighborFinset] at hw ⊢
          rcases hw with ⟨h1, _, _⟩ | ⟨K', h2⟩
          · exact absurd (hRH_le h1) (hdisj_sides K v hvK hvU w)
          · have hEq : K' = K := hK_uniq K' K v (hfR_le K' h2).1 hvK
            subst hEq; exact h2
        calc R.degree v = (R.neighborFinset v).card := (R.card_neighborFinset_eq_degree v).symm
          _ ≤ ((fR K).neighborFinset v).card := Finset.card_le_card hsub
          _ = (fR K).degree v := (fR K).card_neighborFinset_eq_degree v
          _ ≤ α' := hfR_deg K v
      · push Not at hvK
        have hsub : R.neighborFinset v ⊆ R_H.neighborFinset v := by
          intro w hw
          rw [mem_neighborFinset] at hw ⊢
          rcases hw with ⟨h1, _, _⟩ | ⟨K', h2⟩
          · exact h1
          · exact absurd (hvK K' (hfR_le K' h2).1) (hfR_le K' h2).2.2.2.1
        calc R.degree v = (R.neighborFinset v).card := (R.card_neighborFinset_eq_degree v).symm
          _ ≤ (R_H.neighborFinset v).card := Finset.card_le_card hsub
          _ = R_H.degree v := R_H.card_neighborFinset_eq_degree v
          _ ≤ α' := hRH_deg v
    · intro _ v
      by_cases hvK : ∃ K : {K // K ∈ Ks.toFinset}, v ∈ K.val ∧ v ∉ U
      · rcases hvK with ⟨K, hvK, hvU⟩
        have hvB : v ∉ fB K := fun h => hvU (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨K, Finset.mem_univ _, Finset.mem_union_right _ h⟩)))
        have hsub : (deleteVertsEdges G U \ R).neighborFinset v ⊆
            (inducedOn (deleteVertsEdges G U) K.val \ fR K).neighborFinset v := by
          intro w hw
          rw [mem_neighborFinset] at hw ⊢
          have hwK : w ∈ K.val := hno_ext K v hvK hvB w hw.1.1
          refine ⟨⟨hvK, hwK, hw.1⟩, fun h => hw.2 (Or.inr ⟨K, h⟩)⟩
        calc (deleteVertsEdges G U \ R).degree v
            = ((deleteVertsEdges G U \ R).neighborFinset v).card :=
                ((deleteVertsEdges G U \ R).card_neighborFinset_eq_degree v).symm
          _ ≤ ((inducedOn (deleteVertsEdges G U) K.val \ fR K).neighborFinset v).card :=
                Finset.card_le_card hsub
          _ = (inducedOn (deleteVertsEdges G U) K.val \ fR K).degree v :=
                (inducedOn (deleteVertsEdges G U) K.val \ fR K).card_neighborFinset_eq_degree v
          _ ≤ β' := hfB_deg K v
      · push Not at hvK
        have hsub : (deleteVertsEdges G U \ R).neighborFinset v ⊆
            (deleteVertsEdges H_t U_H \ R_H).neighborFinset v := by
          intro w hw
          rw [mem_neighborFinset] at hw ⊢
          have hvU : v ∉ U := hw.1.2.1
          have hwU : w ∉ U := hw.1.2.2
          have hv_notK : ∀ K ∈ Ks, v ∉ K := fun K hK hvIn =>
            hvU (hvK ⟨K, List.mem_toFinset.mpr hK⟩ hvIn)
          have hrem_adj : G_rem.Adj v w := by
            by_contra hnot
            obtain ⟨_, K, hK, hvIn, _⟩ := adj_sdiff_delIntEdgesList ⟨hw.1.1, hnot⟩
            exact hv_notK K hK hvIn
          have hHt_adj : (deleteVertsEdges H_t U_H).Adj v w :=
            ⟨⟨hrem_adj,
              fun h => hvU (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
              fun h => hwU (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩,
             fun h => hvU (Finset.mem_union_right _ h),
             fun h => hwU (Finset.mem_union_right _ h)⟩
          exact ⟨hHt_adj, fun h => hw.2 (Or.inl ⟨h, hvU, hwU⟩)⟩
        calc (deleteVertsEdges G U \ R).degree v
            = ((deleteVertsEdges G U \ R).neighborFinset v).card :=
                ((deleteVertsEdges G U \ R).card_neighborFinset_eq_degree v).symm
          _ ≤ ((deleteVertsEdges H_t U_H \ R_H).neighborFinset v).card :=
                Finset.card_le_card hsub
          _ = (deleteVertsEdges H_t U_H \ R_H).degree v :=
                (deleteVertsEdges H_t U_H \ R_H).card_neighborFinset_eq_degree v
          _ ≤ β' := hBH_deg v
  -- Bound `U.card`!
  have hUKs_card : U_Ks.card ≤ (Ks.map (fun K => (K.card - 1) / 2 + bdryDef G D K)).sum := by
    calc U_Ks.card
        ≤ ∑ K : {K // K ∈ Ks.toFinset}, (fA K ∪ fB K).card := Finset.card_biUnion_le
      _ ≤ ∑ K : {K // K ∈ Ks.toFinset}, ((fA K).card + (fB K).card) :=
          Finset.sum_le_sum (fun K _ => Finset.card_union_le _ _)
      _ ≤ ∑ K : {K // K ∈ Ks.toFinset}, ((K.val.card - 1) / 2 + bdryDef G D K.val) :=
          Finset.sum_le_sum (fun K _ => Nat.add_le_add (hfA_card K) (hfB_card K))
      _ = ∑ K ∈ Ks.toFinset, ((K.card - 1) / 2 + bdryDef G D K) :=
          Finset.sum_coe_sort Ks.toFinset (fun K => (K.card - 1) / 2 + bdryDef G D K)
      _ = (Ks.map (fun K => (K.card - 1) / 2 + bdryDef G D K)).sum :=
          List.sum_toFinset _ hnd
  have hU_le : U.card ≤ U_Ks.card + X_hi.card + U_H.card := by
    calc U.card ≤ (U_Ks ∪ X_hi).card + U_H.card := Finset.card_union_le _ _
      _ ≤ U_Ks.card + X_hi.card + U_H.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have htau := tauAB_le_of_coloring hcol_GU
  rw [hUH_card] at hU_le
  omega

/-! ### Part 2: 2-Level Lovász + `t_deg`-Shift Closure (`Ks ++ Ls`, `X_hi ∪ X_lo`) -/

/-- Helper: `deleteVertsEdges` commutes with `delIntEdgesList`. -/
lemma delIntEdgesList_deleteVertsEdges {N : ℕ} (G : SimpleGraph (Fin N))
    (X : Finset (Fin N)) (Ls : List (Finset (Fin N))) :
    delIntEdgesList (deleteVertsEdges G X) Ls = deleteVertsEdges (delIntEdgesList G Ls) X := by
  induction Ls generalizing G with
  | nil => rfl
  | cons L rest ih =>
    simp only [delIntEdgesList]
    have h1 : delIntEdges (deleteVertsEdges G X) L = deleteVertsEdges (delIntEdges G L) X := by
      ext u v
      simp only [delIntEdges, deleteVertsEdges, sdiff_adj, inducedOn]
      tauto
    rw [h1, ih (delIntEdges G L)]

/-- Helper: `deleteVertsEdges (deleteVertsEdges G X₁) X₂ = deleteVertsEdges G (X₁ ∪ X₂)`. -/
lemma deleteVertsEdges_union {N : ℕ} (G : SimpleGraph (Fin N)) (X₁ X₂ : Finset (Fin N)) :
    deleteVertsEdges (deleteVertsEdges G X₁) X₂ = deleteVertsEdges G (X₁ ∪ X₂) := by
  ext u v
  simp only [deleteVertsEdges, Finset.mem_union, not_or]
  tauto

/-- **2-Level Lovász + `t_deg`-Shift IH Bound (`shift_two_level_ih_bound`)**:
Given:
- Level-1 Lovász components `Ks` at degree `D` (`hcomp`),
- High-degree vertices `X_hi` extracted from `G_rem := delIntEdgesList G Ks` at degree `t + 1`,
- Level-2 Lovász components `Ls` at degree `t` in `H_t := deleteVertsEdges G_rem X_hi`
  with `(D - 1) / 3 < t` (making every `L ∈ Ls` automatically disjoint from every `K ∈ Ks`!),
- Low-degree vertices `X_lo` extracted from `H_t' := delIntEdgesList H_t Ls` at degree `t`
  (automatically disjoint from `X_hi`!),
and any `δ : ℕ` with `hshift_d(Ks ++ Ls, X_hi ∪ X_lo, δ)`:
`D * w_K + e_K + (t + 1) * X_hi.card + t * w_L + e_L + t * X_lo.card + (targetLFam F - ∑_{h=1}^{D+1} min(W_h, Δ_2)) ≤ e(G)`! -/
theorem shift_two_level_ih_bound {N D α β t α' β' : ℕ} (hD : 5 ≤ D) (hα : 3 ≤ α)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (ht_lo : (D - 1) / 3 < t) (_ht_le : t ≤ D)
    (Ks : List (Finset (Fin N))) (hndK : Ks.Nodup) (hdisjK : Ks.Pairwise Disjoint)
    (hcompK : ∀ K ∈ Ks, LovaszComp G D α β K)
    (he_delK : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hGrem_deg : ∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    (X_hi : Finset (Fin N))
    (he_Xhi : (t + 1) * X_hi.card + (deleteVertsEdges (delIntEdgesList G Ks) X_hi).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (Ls : List (Finset (Fin N))) (hndL : Ls.Nodup) (hdisjL : Ls.Pairwise Disjoint)
    (hcompL : ∀ L ∈ Ls, LovaszComp (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t α' β' L)
    (he_delL : (deleteVertsEdges (delIntEdgesList G Ks) X_hi).edgeSet.ncard =
      t * (Ls.map (fun L => (L.card - 1) / 2)).sum +
      (Ls.map (fun L => (t - bdryDef (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t L) / 2)).sum +
      (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).edgeSet.ncard)
    (X_lo : Finset (Fin N))
    (hXlo_deg : ∀ v ∈ X_lo, t ≤ (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).degree v)
    (he_Xlo : t * X_lo.card +
      (deleteVertsEdges (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls) X_lo).edgeSet.ncard ≤
      (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).edgeSet.ncard)
    (δ : ℕ)
    (hpos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ)
    (hshift_d : (∀ C ∈ Ks ++ Ls, C.card / 2 ≤ (X_hi ∪ X_lo).card + 3 * δ + 1) ∨
      (∃ C₁ ∈ Ks ++ Ls, 2 * (C₁.card / 2) ≤
          ((Ks ++ Ls).map (fun C => C.card / 2)).sum + (X_hi ∪ X_lo).card + δ + 1 ∧
        ∀ C ∈ Ks ++ Ls, C ≠ C₁ → C.card / 2 ≤ (X_hi ∪ X_lo).card + 3 * δ + 1)) :
    let F := dkFam n m d k
    let H_t := deleteVertsEdges (delIntEdgesList G Ks) X_hi
    let w_K := (Ks.map (fun K => (K.card - 1) / 2)).sum
    let e_K := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    let w_L := (Ls.map (fun L => (L.card - 1) / 2)).sum
    let e_L := (Ls.map (fun L => (t - bdryDef H_t t L) / 2)).sum
    let Δ₂ := w_K + w_L + X_hi.card + X_lo.card + δ
    D * w_K + e_K + (t + 1) * X_hi.card + t * w_L + e_L + t * X_lo.card +
      (targetLFam F - ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ₂) ≤ G.edgeSet.ncard := by
  intro F H_t w_K e_K w_L e_L Δ₂
  -- 1. Every `K ∈ Ks` is disjoint from every `L ∈ Ls` (by degree gap `b_K ≤ (D - 1) / 3 < t`)!
  have hKL_disj : ∀ K ∈ Ks, ∀ L ∈ Ls, Disjoint K L := by
    intro K hK L hL
    rw [Finset.disjoint_left]; intro v hvK hvL
    have hb_lt := (branch1_lovaszComp_bounds hD hα (hcompK K hK)).1
    have hd1 : H_t.degree v ≤ (delIntEdgesList G Ks).degree v := by
      have hsub : H_t.neighborFinset v ⊆ (delIntEdgesList G Ks).neighborFinset v := fun w hw =>
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hw).1
      calc H_t.degree v = (H_t.neighborFinset v).card := (H_t.card_neighborFinset_eq_degree v).symm
        _ ≤ ((delIntEdgesList G Ks).neighborFinset v).card := Finset.card_le_card hsub
        _ = (delIntEdgesList G Ks).degree v := (delIntEdgesList G Ks).card_neighborFinset_eq_degree v
    have hd2 := hGrem_deg K hK v hvK
    have hd3 := (hcompL L hL).hdeg_G v hvL
    dsimp only [H_t] at hd1
    have hb_div : bdryDef G D K ≤ (D - 1) / 3 := by omega
    omega
  have hdisjKL : (Ks ++ Ls).Pairwise Disjoint := by
    rw [List.pairwise_append]
    exact ⟨hdisjK, hdisjL, hKL_disj⟩
  have hndKL : (Ks ++ Ls).Nodup := by
    rw [List.nodup_append]
    refine ⟨hndK, hndL, fun K hK L hL hEq => ?_⟩
    subst hEq
    have hd := hKL_disj K hK K hL
    have hne : K.Nonempty := by
      rcases (hcompK K hK).hodd with ⟨w, hw⟩; exact Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hne
    exact Finset.disjoint_left.mp hd hv hv
  -- 2. `Disjoint X_hi X_lo` (since `v ∈ X_lo` has degree `≥ t ≥ 1` in `delIntEdgesList H_t Ls`, hence `v ∉ X_hi`)!
  have hX_disj : Disjoint X_hi X_lo := by
    rw [Finset.disjoint_left]; intro v hvhi hvlo
    have ht1 : 1 ≤ t := by omega
    have hdeg_pos : 1 ≤ (delIntEdgesList H_t Ls).degree v := le_trans ht1 (hXlo_deg v hvlo)
    have h0 : (delIntEdgesList H_t Ls).degree v = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [mem_neighborFinset] at hw
      exact (delIntEdgesList_le H_t Ls hw).2.1 hvhi
    omega
  have hX_card : (X_hi ∪ X_lo).card = X_hi.card + X_lo.card := Finset.card_union_of_disjoint hX_disj
  -- 3. Graph identity: `deleteVertsEdges (delIntEdgesList H_t Ls) X_lo = deleteVertsEdges (delIntEdgesList G (Ks ++ Ls)) (X_hi ∪ X_lo)`!
  have hgraph_eq : deleteVertsEdges (delIntEdgesList H_t Ls) X_lo =
      deleteVertsEdges (delIntEdgesList G (Ks ++ Ls)) (X_hi ∪ X_lo) := by
    dsimp only [H_t]
    rw [delIntEdgesList_deleteVertsEdges, deleteVertsEdges_union, delIntEdgesList_append]
  -- 4. Sum of half-cardinalities equals `w_K + w_L`!
  have hoddKL : ∀ C ∈ Ks ++ Ls, Odd C.card := fun C hC => by
    rcases List.mem_append.mp hC with hK | hL
    · exact (hcompK C hK).hodd
    · exact (hcompL C hL).hodd
  have hw_eq : ((Ks ++ Ls).map (fun C => C.card / 2)).sum = w_K + w_L := by
    rw [List.map_append, List.sum_append]
    have h1 := lovasz_sum_half_eq Ks hcompK
    have h2 := lovasz_sum_half_eq Ls hcompL
    dsimp only [w_K, w_L]; omega
  -- 5. Apply `shift_dkFam_plus_delta` to `(Ks ++ Ls, X_hi ∪ X_lo, δ)`!
  have hArrH : ArrowsFam (deleteVertsEdges (delIntEdgesList H_t Ls) X_lo) (dkFam n m (d + Δ₂) k) := by
    rw [hgraph_eq]
    have h := shift_dkFam_plus_delta hn hm hG (Ks ++ Ls) hndKL hdisjKL hoddKL (X_hi ∪ X_lo) δ hshift_d
    have hΔ_eq : ((Ks ++ Ls).map (fun C => C.card / 2)).sum + (X_hi ∪ X_lo).card + δ = Δ₂ := by
      rw [hw_eq, hX_card]; dsimp only [Δ₂]; omega
    rw [hΔ_eq] at h; exact h
  -- 6. Apply `IH_dk` to `dkFam n m (d + Δ₂) k`!
  obtain ⟨hL_sub, hlt⟩ := targetLFam_dkFam_shift_loss hn hm hell (Δ := Δ₂) hpos
  have hH_lb : targetLFam (dkFam n m (d + Δ₂) k) ≤
      (deleteVertsEdges (delIntEdgesList H_t Ls) X_lo).edgeSet.ncard :=
    hIH hn hm hArrH hlt
  have he_chain : D * w_K + e_K + (t + 1) * X_hi.card + t * w_L + e_L + t * X_lo.card +
      (deleteVertsEdges (delIntEdgesList H_t Ls) X_lo).edgeSet.ncard ≤ G.edgeSet.ncard := by
    dsimp only [H_t, w_K, e_K, w_L, e_L] at he_delK he_Xhi he_delL he_Xlo ⊢
    omega
  dsimp only [F, H_t, w_K, e_K, w_L, e_L, Δ₂] at hL_sub hH_lb he_chain ⊢
  omega

/-- **Closed-Form 2-Level Shift Corollary (`dkFam_step3_branch1_two_level_close`)**:
Closes `targetLFam F ≤ G.edgeSet.ncard` whenever `hshift_d(Ks ++ Ls, X_hi ∪ X_lo, δ)` holds AND
for some `s_t ≥ 0` (e.g. `s_t = 0` for direct margin, or `s_t = w_L - γ_L` for USD margin):
- `min (layerW F t) Δ₂ + s_t ≤ Δ₂` (automatic for `s_t = 0`, and for `s_t = w_L - γ_L` when `W_t ≤ Δ₂ - (w_L - γ_L)`), and
- `t * δ + ∑ h ∈ Finset.Icc (t + 1) (D + 1), layerW F h ≤ (D - t) * w_K + e_K + X_hi.card + e_L + s_t`! -/
theorem dkFam_step3_branch1_two_level_close {N D α β t α' β' : ℕ} (hD : 5 ≤ D) (hα : 3 ≤ α)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (ht_lo : (D - 1) / 3 < t) (ht_le : t ≤ D)
    (Ks : List (Finset (Fin N))) (hndK : Ks.Nodup) (hdisjK : Ks.Pairwise Disjoint)
    (hcompK : ∀ K ∈ Ks, LovaszComp G D α β K)
    (he_delK : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hGrem_deg : ∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    (X_hi : Finset (Fin N))
    (he_Xhi : (t + 1) * X_hi.card + (deleteVertsEdges (delIntEdgesList G Ks) X_hi).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (Ls : List (Finset (Fin N))) (hndL : Ls.Nodup) (hdisjL : Ls.Pairwise Disjoint)
    (hcompL : ∀ L ∈ Ls, LovaszComp (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t α' β' L)
    (he_delL : (deleteVertsEdges (delIntEdgesList G Ks) X_hi).edgeSet.ncard =
      t * (Ls.map (fun L => (L.card - 1) / 2)).sum +
      (Ls.map (fun L => (t - bdryDef (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t L) / 2)).sum +
      (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).edgeSet.ncard)
    (X_lo : Finset (Fin N))
    (hXlo_deg : ∀ v ∈ X_lo, t ≤ (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).degree v)
    (he_Xlo : t * X_lo.card +
      (deleteVertsEdges (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls) X_lo).edgeSet.ncard ≤
      (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).edgeSet.ncard)
    (δ s_t : ℕ)
    (hpos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ)
    (hshift_d : (∀ C ∈ Ks ++ Ls, C.card / 2 ≤ (X_hi ∪ X_lo).card + 3 * δ + 1) ∨
      (∃ C₁ ∈ Ks ++ Ls, 2 * (C₁.card / 2) ≤
          ((Ks ++ Ls).map (fun C => C.card / 2)).sum + (X_hi ∪ X_lo).card + δ + 1 ∧
        ∀ C ∈ Ks ++ Ls, C ≠ C₁ → C.card / 2 ≤ (X_hi ∪ X_lo).card + 3 * δ + 1))
    (hslack_t : min (layerW (dkFam n m d k) t)
      ((Ks.map (fun K => (K.card - 1) / 2)).sum +
        (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ) + s_t ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum +
        (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ)
    (hmargin : t * δ + ∑ h ∈ Finset.Icc (t + 1) (D + 1), layerW (dkFam n m d k) h ≤
      (D - t) * (Ks.map (fun K => (K.card - 1) / 2)).sum +
        (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + X_hi.card +
        (Ls.map (fun L => (t - bdryDef (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t L) / 2)).sum + s_t) :
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard := by
  have hsh := shift_two_level_ih_bound hD hα hn hm hG hell hIH ht_lo ht_le
    Ks hndK hdisjK hcompK he_delK hGrem_deg X_hi he_Xhi Ls hndL hdisjL hcompL he_delL X_lo hXlo_deg he_Xlo
    δ hpos hshift_d
  dsimp only at hsh
  set F := dkFam n m d k
  set w_K := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set w_L := (Ls.map (fun L => (L.card - 1) / 2)).sum
  set Δ₂ := w_K + w_L + X_hi.card + X_lo.card + δ
  have ht1 : 1 ≤ t := by omega
  have hsplit1 : Finset.Icc 1 (D + 1) = Finset.Icc 1 t ∪ Finset.Icc (t + 1) (D + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj1 : Disjoint (Finset.Icc 1 t) (Finset.Icc (t + 1) (D + 1)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hsplit2 : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot_t : t ∉ Finset.Icc 1 (t - 1) := by simp; omega
  have hsum_lo : ∑ h ∈ Finset.Icc 1 t, min (layerW F h) Δ₂ + s_t ≤ t * Δ₂ := by
    rw [hsplit2, Finset.sum_insert hnot_t]
    have hpre : ∑ h ∈ Finset.Icc 1 (t - 1), min (layerW F h) Δ₂ ≤ (t - 1) * Δ₂ := by
      calc ∑ h ∈ Finset.Icc 1 (t - 1), min (layerW F h) Δ₂
          ≤ ∑ _h ∈ Finset.Icc 1 (t - 1), Δ₂ := Finset.sum_le_sum (fun _ _ => min_le_right _ _)
        _ = (t - 1) * Δ₂ := by simp [Nat.card_Icc]
    have htmul : (t - 1) * Δ₂ + Δ₂ = t * Δ₂ := by
      have : (t - 1) + 1 = t := by omega
      conv_rhs => rw [← this, Nat.add_mul, one_mul]
    dsimp only [F, Δ₂, w_K, w_L] at hslack_t hpre htmul ⊢
    omega
  have hsum_hi : ∑ h ∈ Finset.Icc (t + 1) (D + 1), min (layerW F h) Δ₂ ≤
      ∑ h ∈ Finset.Icc (t + 1) (D + 1), layerW F h :=
    Finset.sum_le_sum (fun _ _ => min_le_left _ _)
  have hsum_tot : ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ₂ + s_t ≤
      t * Δ₂ + ∑ h ∈ Finset.Icc (t + 1) (D + 1), layerW F h := by
    rw [hsplit1, Finset.sum_union hdisj1]; omega
  have hmul_Δ : t * Δ₂ = t * w_K + t * w_L + t * X_hi.card + t * X_lo.card + t * δ := by
    dsimp only [Δ₂]; ring
  have hmul_D : (D - t) * w_K + t * w_K = D * w_K := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ht_le]
  have hmul_X : (t + 1) * X_hi.card = t * X_hi.card + X_hi.card := by ring
  dsimp only [F, w_K, w_L, Δ₂] at hsh hsum_tot hmul_Δ hmul_D hmul_X hmargin ⊢
  omega

/-! ### Part 4: Upgraded Pure Branch I Master Dispatcher (`dkFam_step3_branch1_v2`) -/

/-- **Upgraded Pure Branch I Master Dispatcher (`dkFam_step3_branch1_v2`)**:
Extends `dkFam_step3_branch1_dispatch` by also automatically closing:
- **Regime 5 (Universal `τ`-Layer Slack Closure)**: whenever
  `lenFam F - matchingNum G ≤ ∑ k ∈ Icc 1 D, (layerT G k - layerW F (k + 1))`;
- **Regime 6 (2-Level Lovász + `t_deg`-Shift + USD Closure, ALL `D ≥ 5`)**: whenever for ANY
  `(D - 1) / 3 < t ≤ D`, `X_hi` (deg `t + 1`), Level-2 Lovász components `Ls` (at `(α', β')` in `H_t`),
  `X_lo` (deg `t`), and `(δ, s_t)`, the 2-level shift + slack margin holds (which directly closes the
  `G_fake'` witness `D = 6, a = [4, 2^{110}], b = [4, 1^{200}], K_1` and all similar 2-level spikes!). -/
theorem dkFam_step3_branch1_v2 {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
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
    (hresid_v2 : ∀ {n' m' : List ℕ}, IsValidSeq n' → IsValidSeq m' →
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
      (∑ j ∈ Finset.Icc 1 D, (layerT G j - layerW (dkFam n' m' d k) (j + 1)) <
        lenFam (dkFam n' m' d k) - matchingNum G) →
      targetLFam (dkFam n' m' d k) - (lenFam (dkFam n' m' d k) - matchingNum G) ≤ G.edgeSet.ncard →
      (¬ ∃ (t α' β' : ℕ), (D - 1) / 3 < t ∧ t ≤ D ∧
        ∃ (X_hi : Finset (Fin N)) (Ls : List (Finset (Fin N))) (X_lo : Finset (Fin N)) (δ s_t : ℕ),
          (t + 1) * X_hi.card + (deleteVertsEdges (delIntEdgesList G Ks) X_hi).edgeSet.ncard ≤
            (delIntEdgesList G Ks).edgeSet.ncard ∧
          Ls.Nodup ∧ Ls.Pairwise Disjoint ∧
          (∀ L ∈ Ls, LovaszComp (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t α' β' L) ∧
          (deleteVertsEdges (delIntEdgesList G Ks) X_hi).edgeSet.ncard =
            t * (Ls.map (fun L => (L.card - 1) / 2)).sum +
            (Ls.map (fun L => (t - bdryDef (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t L) / 2)).sum +
            (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).edgeSet.ncard ∧
          (∀ v ∈ X_lo, t ≤ (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).degree v) ∧
          t * X_lo.card +
            (deleteVertsEdges (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls) X_lo).edgeSet.ncard ≤
            (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).edgeSet.ncard ∧
          1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum +
            (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ ∧
          ((∀ C ∈ Ks ++ Ls, C.card / 2 ≤ (X_hi ∪ X_lo).card + 3 * δ + 1) ∨
            (∃ C₁ ∈ Ks ++ Ls, 2 * (C₁.card / 2) ≤
                ((Ks ++ Ls).map (fun C => C.card / 2)).sum + (X_hi ∪ X_lo).card + δ + 1 ∧
              ∀ C ∈ Ks ++ Ls, C ≠ C₁ → C.card / 2 ≤ (X_hi ∪ X_lo).card + 3 * δ + 1)) ∧
          min (layerW (dkFam n' m' d k) t)
            ((Ks.map (fun K => (K.card - 1) / 2)).sum +
              (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ) + s_t ≤
            (Ks.map (fun K => (K.card - 1) / 2)).sum +
              (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ ∧
          t * δ + ∑ h ∈ Finset.Icc (t + 1) (D + 1), layerW (dkFam n' m' d k) h ≤
            (D - t) * (Ks.map (fun K => (K.card - 1) / 2)).sum +
              (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + X_hi.card +
              (Ls.map (fun L => (t - bdryDef (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t L) / 2)).sum + s_t) →
      targetLFam (dkFam n' m' d k) ≤ G.edgeSet.ncard) :
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard := by
  refine dkFam_step3_branch1_dispatch hD hn hm hG hell hdeg hnu hIH
    a_star b_star hmem_star ha_lo hb_lo hsum_star hWtop_b1 ?_
  intro n' m' hn' hm' hG' hell' hnu' hIH' α β hα_odd hα3 hβ2 hsum hWtop'
    Ks hnd hdisj hcomp hrem_col he_del hGrem_deg X hX_deg hH_deg he_X
    hlen_lt hWtop_len hsh _hsh_d _hsh_t hFLB
  -- Close if the surplus across the layers pays for the matching deficit.
  by_cases hUT : lenFam (dkFam n' m' d k) - matchingNum G ≤
        ∑ j ∈ Finset.Icc 1 D, (layerT G j - layerW (dkFam n' m' d k) (j + 1))
  · exact dkFam_step3_universal_tau_layer_close (isValidFam_dkFam hn' hm' d k) hG' hell' hUT
  -- Regime 6: 2-Level Lovász + `t_deg`-Shift + USD Closure!
  by_cases h2L : ∃ (t α' β' : ℕ), (D - 1) / 3 < t ∧ t ≤ D ∧
      ∃ (X_hi : Finset (Fin N)) (Ls : List (Finset (Fin N))) (X_lo : Finset (Fin N)) (δ s_t : ℕ),
        (t + 1) * X_hi.card + (deleteVertsEdges (delIntEdgesList G Ks) X_hi).edgeSet.ncard ≤
          (delIntEdgesList G Ks).edgeSet.ncard ∧
        Ls.Nodup ∧ Ls.Pairwise Disjoint ∧
        (∀ L ∈ Ls, LovaszComp (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t α' β' L) ∧
        (deleteVertsEdges (delIntEdgesList G Ks) X_hi).edgeSet.ncard =
          t * (Ls.map (fun L => (L.card - 1) / 2)).sum +
          (Ls.map (fun L => (t - bdryDef (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t L) / 2)).sum +
          (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).edgeSet.ncard ∧
        (∀ v ∈ X_lo, t ≤ (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).degree v) ∧
        t * X_lo.card +
          (deleteVertsEdges (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls) X_lo).edgeSet.ncard ≤
          (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).edgeSet.ncard ∧
        1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum +
          (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ ∧
        ((∀ C ∈ Ks ++ Ls, C.card / 2 ≤ (X_hi ∪ X_lo).card + 3 * δ + 1) ∨
          (∃ C₁ ∈ Ks ++ Ls, 2 * (C₁.card / 2) ≤
              ((Ks ++ Ls).map (fun C => C.card / 2)).sum + (X_hi ∪ X_lo).card + δ + 1 ∧
            ∀ C ∈ Ks ++ Ls, C ≠ C₁ → C.card / 2 ≤ (X_hi ∪ X_lo).card + 3 * δ + 1)) ∧
        min (layerW (dkFam n' m' d k) t)
          ((Ks.map (fun K => (K.card - 1) / 2)).sum +
            (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ) + s_t ≤
          (Ks.map (fun K => (K.card - 1) / 2)).sum +
            (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ ∧
        t * δ + ∑ h ∈ Finset.Icc (t + 1) (D + 1), layerW (dkFam n' m' d k) h ≤
          (D - t) * (Ks.map (fun K => (K.card - 1) / 2)).sum +
            (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + X_hi.card +
            (Ls.map (fun L => (t - bdryDef (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t L) / 2)).sum + s_t
  · rcases h2L with ⟨t, α', β', ht_lo, ht_le, X_hi, Ls, X_lo, δ, s_t,
      he_Xhi, hndL, hdisjL, hcompL, he_delL, hXlo_deg, he_Xlo, hpos, hsd, hslack, hmarg⟩
    exact dkFam_step3_branch1_two_level_close hD hα3 hn' hm' hG' hell' hIH' ht_lo ht_le
      Ks hnd hdisj hcomp he_del hGrem_deg X_hi he_Xhi Ls hndL hdisjL hcompL he_delL
      X_lo hXlo_deg he_Xlo δ s_t hpos hsd hslack hmarg
  · exact hresid_v2 hn' hm' hG' hell' hnu' hIH' hα_odd hα3 hβ2 hsum hWtop'
      Ks hnd hdisj hcomp hrem_col he_del hGrem_deg X hX_deg hH_deg he_X
      hlen_lt hWtop_len hsh (Nat.lt_of_not_le hUT) hFLB h2L

end Erdos561
