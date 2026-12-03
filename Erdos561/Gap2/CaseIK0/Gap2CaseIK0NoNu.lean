module

public import Erdos561.Gap2.CaseIK0.Gap2CaseIK0Dom
public import Erdos561.Gap2.CaseIK0.Gap2CaseIK0MaxCut
public import Erdos561.Gap2.CaseIK0.Gap2CaseIK0Dom6

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Vertex-Edge Capacity Bound on `K* \ A_x ∪ H` -/

/-- Small helper: if a finite set `J_H` indexes pairwise vertex-disjoint edges of `H`,
then `J_H.card ≤ matchingNum H`. -/
private lemma card_le_matchingNum_of_disj_edges {N : ℕ} {H : SimpleGraph (Fin N)}
    {ι : Type*} [DecidableEq ι] (J : Finset ι) (u v : ι → Fin N)
    (hH : ∀ j ∈ J, H.Adj (u j) (v j))
    (hu_inj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, u j₁ = u j₂ → j₁ = j₂)
    (hv_inj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, v j₁ = v j₂ → j₁ = j₂)
    (huv_disj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, u j₁ ≠ v j₂) :
    J.card ≤ matchingNum H := by
  let M : SimpleGraph (Fin N) :=
    { Adj := fun x y => ∃ j ∈ J, (x = u j ∧ y = v j) ∨ (x = v j ∧ y = u j)
      symm := ⟨fun _ _ ⟨j, hj, h⟩ => ⟨j, hj, h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩⟩
      loopless := ⟨fun _ ⟨j, hj, h⟩ => by
        rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
        · exact huv_disj j hj j hj h2
        · exact huv_disj j hj j hj h2.symm⟩ }
  have hMle : M ≤ H := fun _ _ ⟨j, hj, h⟩ => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hH j hj; exact (hH j hj).symm
  have hMdeg : ∀ x : Fin N, M.degree x ≤ 1 := fun x => by
    rw [← M.card_neighborFinset_eq_degree, Finset.card_le_one]
    intro a ha b hb
    obtain ⟨j₁, hj₁, h1⟩ := (mem_neighborFinset ..).mp ha
    obtain ⟨j₂, hj₂, h2⟩ := (mem_neighborFinset ..).mp hb
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨hEq, rfl⟩ | ⟨hEq, rfl⟩
    · rw [hu_inj j₁ hj₁ j₂ hj₂ hEq]
    · exact absurd hEq (huv_disj j₁ hj₁ j₂ hj₂)
    · exact absurd hEq.symm (huv_disj j₂ hj₂ j₁ hj₁)
    · rw [hv_inj j₁ hj₁ j₂ hj₂ hEq]
  have hMcard : M.edgeSet.ncard = J.card := by
    rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
    have hEq_set : M.edgeFinset = J.attach.image (fun j => s(u j.1, v j.1)) := by
      ext e
      refine Sym2.ind (fun x y => ?_) e
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨j, hj, rfl⟩
        · exact ⟨j, hj, Sym2.eq_swap⟩
      · rintro ⟨j, hj, hEq⟩
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨j, hj, Or.inr ⟨rfl, rfl⟩⟩
    have hinj : Function.Injective (fun j : {j // j ∈ J} => s(u j.1, v j.1)) := fun j₁ j₂ hEq => by
      rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, _⟩
      · exact Subtype.ext (hu_inj j₁.1 j₁.2 j₂.1 j₂.2 h0)
      · exact absurd h0 (huv_disj j₁.1 j₁.2 j₂.1 j₂.2)
    rw [hEq_set, Finset.card_image_of_injective _ hinj, Finset.card_attach]
  exact le_matchingNum_of_hasMatchingOfSize ⟨M, hMle, fun x => by convert hMdeg x, hMcard⟩

/-- Small helper: if `ax.length = W₁ + r` (`|Ax| = r - 1`), then the Red graph `E(Ks₁) ∪ E_{K*}(Ax)`
cannot contain a copy of `starForestL ax`. -/
private lemma no_copy_starForest_in_Ks1_Ax {N r : ℕ} {R : SimpleGraph (Fin N)}
    {ax : List ℕ} (hax : IsValidSeq ax)
    {Ks₁ : Finset (Finset (Fin N))} {Ax : Finset (Fin N)}
    (hAx_card : Ax.card = r - 1) (hr1 : 1 ≤ r)
    (hax_len : ax.length = (∑ K ∈ Ks₁, K.card / 2) + r)
    (hR_edge : ∀ u v, R.Adj u v → (∃ K ∈ Ks₁, u ∈ K ∧ v ∈ K) ∨ u ∈ Ax ∨ v ∈ Ax) :
    ¬ Nonempty ((starForestL ax).Copy R) := by
  rintro ⟨c⟩
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set I_A := Finset.univ.filter (fun i : Fin ax.length => ∃ l : Fin (ax[i] + 1), c ⟨i, l⟩ ∈ Ax)
  have hIA_le : I_A.card ≤ Ax.card := stars_touching_le_card c Ax
  set I_rem := Finset.univ \ I_A
  have hrem_in : ∀ i ∈ I_rem, ∃ K ∈ Ks₁, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩ ∈ K := by
    intro i hi
    have hpos := isValidSeq_pos hax i
    have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, ⟨1, by omega⟩⟩) :=
      c.toHom.map_rel (starForest_adj_center_leaf (s := ax.length) (n := fun t => ax[t]) i ⟨0, by omega⟩)
    rcases hR_edge _ _ hRadj with ⟨K, hK1, hu, hv⟩ | huA | hvA
    · exact ⟨K, hK1, hu, hv⟩
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, huA⟩) (Finset.mem_sdiff.mp hi).2
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by omega⟩, hvA⟩) (Finset.mem_sdiff.mp hi).2
  have hrem_le : I_rem.card ≤ W₁ := by
    have hsub_u : I_rem ⊆ Ks₁.biUnion (fun K =>
        I_rem.filter (fun i => c ⟨i, 0⟩ ∈ K ∧ c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩ ∈ K)) := fun i hi => by
      obtain ⟨K, hK1, hu, hv⟩ := hrem_in i hi
      exact Finset.mem_biUnion.mpr ⟨K, hK1, Finset.mem_filter.mpr ⟨hi, hu, hv⟩⟩
    refine le_trans (Finset.card_le_card hsub_u) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K _ => ?_)))
    set S_K := I_rem.filter (fun i => c ⟨i, 0⟩ ∈ K ∧ c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩ ∈ K)
    have hinj0 : Function.Injective (fun i : Fin ax.length => c ⟨i, 0⟩) := fun _ _ h => congrArg Sigma.fst (c.injective h)
    have hinj1 : Function.Injective (fun i : Fin ax.length => c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩) :=
      fun _ _ h => congrArg Sigma.fst (c.injective h)
    have hdisj01 : Disjoint (S_K.image (fun i => c ⟨i, 0⟩))
        (S_K.image (fun i => c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩)) :=
      Finset.disjoint_left.mpr (fun _ h0 h1 => by
        rcases Finset.mem_image.mp h0 with ⟨i0, _, rfl⟩
        rcases Finset.mem_image.mp h1 with ⟨i1, _, hEq⟩
        have hsig := c.injective hEq; have hi : i1 = i0 := congrArg Sigma.fst hsig
        subst hi; have h2 := eq_of_heq (Sigma.ext_iff.mp hsig).2; simp [Fin.ext_iff] at h2)
    have hsubK : S_K.image (fun i => c ⟨i, 0⟩) ∪ S_K.image (fun i => c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩) ⊆ K :=
      Finset.union_subset
        (fun _ hv => by rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2.1)
        (fun _ hv => by rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2.2)
    have hc := Finset.card_le_card hsubK
    rw [Finset.card_union_of_disjoint hdisj01, Finset.card_image_of_injective _ hinj0,
        Finset.card_image_of_injective _ hinj1] at hc; omega
  have hpart := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin ax.length)) I_A
  have hi : ((Finset.univ : Finset (Fin ax.length)) ∩ I_A).card ≤ I_A.card := Finset.card_le_card Finset.inter_subset_right
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  dsimp only [I_rem] at hrem_le; omega

/-- Coloring `E(Ks₁) ∪ E_{K*}(A_x)` Red (`|A_x| = r - 1`, where `ax.length = W₁ + r`, `1 ≤ r ≤ w`)
forces Blue `starForestL bx`; dropping `M = W₂ + X.card` stars hitting `Ks₂ ∪ X` leaves `bx.drop M`
inside `(K* \ A_x) ∪ H`, giving:
`excessSum (bx.drop M) + 2 * (bx.drop M).length ≤ (2 * w + 2 - r) + H.edgeSet.ncard + matchingNum H`. -/
theorem ax_bx_star_vertex_bound {N w r : ℕ} {G : SimpleGraph (Fin N)}
    {ax bx : List ℕ} (hax : IsValidSeq ax) (hbx : IsValidSeq bx)
    (hArr : Arrows G (starForestL ax) (starForestL bx))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hr1 : 1 ≤ r) (hrw : r ≤ w)
    (hax_len : ax.length = (∑ K ∈ Ks₁, K.card / 2) + r) :
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let bx' := bx.drop (W₂ + X.card)
    excessSum bx' + 2 * bx'.length ≤ (2 * w + 2 - r) + H.edgeSet.ncard + matchingNum H := by
  intro W₂ H bx'
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  obtain ⟨Ax, hAxK, hAx_card⟩ := Finset.exists_subset_card_eq (s := K_star) (n := r - 1) (by omega)
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => G.Adj u v ∧
        ((∃ K ∈ Ks₁, u ∈ K ∧ v ∈ K) ∨ (u ∈ K_star ∧ v ∈ K_star ∧ (u ∈ Ax ∨ v ∈ Ax)))
      symm := ⟨fun _ _ h => ⟨h.1.symm, by
        rcases h.2 with ⟨K, hK1, hu, hv⟩ | ⟨hu, hv, huA | hvA⟩
        · exact Or.inl ⟨K, hK1, hv, hu⟩
        · exact Or.inr ⟨hv, hu, Or.inr huA⟩
        · exact Or.inr ⟨hv, hu, Or.inl hvA⟩⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  let B : SimpleGraph (Fin N) := G \ R
  rcases hArr R (fun _ _ h => h.1) with hc | hc
  · exfalso
    exact no_copy_starForest_in_Ks1_Ax (R := R) hax hAx_card hr1 hax_len
      (fun _ _ h => h.2.imp id (fun ⟨_, _, hA⟩ => hA)) hc
  · obtain ⟨c⟩ := hc
    set I_X := Finset.univ.filter (fun i : Fin bx.length => ∃ l : Fin (bx[i] + 1), c ⟨i, l⟩ ∈ X)
    set I_K2 := Finset.univ.filter (fun i : Fin bx.length =>
      ∃ K ∈ Ks₂, ∃ l : Fin bx[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    have hIK2_le : I_K2.card ≤ W₂ := by
      have hsub_u : I_K2 ⊆ Ks₂.biUnion (fun K =>
          I_K2.filter (fun i => ∃ l : Fin bx[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)) := fun i hi => by
        obtain ⟨K, hK2, l, h0, h1⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_biUnion.mpr ⟨K, hK2, Finset.mem_filter.mpr ⟨hi, l, h0, h1⟩⟩
      refine le_trans (Finset.card_le_card hsub_u) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K _ => ?_)))
      set S_K := I_K2.filter (fun i => ∃ l : Fin bx[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
      have hexL : ∀ i : {i // i ∈ S_K}, ∃ l : Fin bx[i.1], c ⟨i.1, 0⟩ ∈ K ∧ c ⟨i.1, l.succ⟩ ∈ K :=
        fun i => (Finset.mem_filter.mp i.2).2
      choose fL hfL0 hfL1 using hexL
      set img0 := S_K.attach.image (fun i => c ⟨i.1, 0⟩)
      set img1 := S_K.attach.image (fun i => c ⟨i.1, (fL i).succ⟩)
      have hinj0 : Function.Injective (fun i : {i // i ∈ S_K} => c ⟨i.1, 0⟩) :=
        fun _ _ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
      have hinj1 : Function.Injective (fun i : {i // i ∈ S_K} => c ⟨i.1, (fL i).succ⟩) :=
        fun _ _ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
      have hdisj01 : Disjoint img0 img1 := Finset.disjoint_left.mpr (fun _ h0 h1 => by
        rcases Finset.mem_image.mp h0 with ⟨i0, _, rfl⟩
        rcases Finset.mem_image.mp h1 with ⟨i1, _, hEq⟩
        have hsig := c.injective hEq
        have hi : i1.1 = i0.1 := congrArg Sigma.fst hsig
        have heq_sub : i1 = i0 := Subtype.ext hi; subst heq_sub
        have h2 := eq_of_heq (Sigma.ext_iff.mp hsig).2; simp [Fin.ext_iff] at h2)
      have hsubK : img0 ∪ img1 ⊆ K := Finset.union_subset
        (fun _ hv => by rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hfL0 i)
        (fun _ hv => by rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hfL1 i)
      have hc := Finset.card_le_card hsubK
      rw [Finset.card_union_of_disjoint hdisj01, Finset.card_image_of_injective _ hinj0,
          Finset.card_image_of_injective _ hinj1, Finset.card_attach] at hc; omega
    set J_rem := (Finset.univ : Finset (Fin bx.length)) \ (I_X ∪ I_K2)
    have hbad_le : (I_X ∪ I_K2).card ≤ W₂ + X.card :=
      le_trans (Finset.card_union_le I_X I_K2) (by omega)
    have hJrem_ge : (bx.drop (W₂ + X.card)).length ≤ J_rem.card := by
      have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin bx.length)) (I_X ∪ I_K2)
      have h2 : ((Finset.univ : Finset (Fin bx.length)) ∩ (I_X ∪ I_K2)).card ≤ (I_X ∪ I_K2).card :=
        Finset.card_le_card Finset.inter_subset_right
      rw [Finset.card_univ, Fintype.card_fin] at h1
      rw [List.length_drop]; dsimp only [J_rem]; omega
    obtain ⟨f, hfinj, hfmem, hge⟩ := exists_inj_drop_ge hbx.2.2 (W₂ + X.card) J_rem hJrem_ge
    change ∀ j : Fin bx'.length, bx'[j] ≤ bx[f j] at hge
    -- Every edge of `j : Fin bx'.length` is either inside `K* \ Ax` or in `H`!
    have hedge : ∀ j : Fin bx'.length, ∀ l : Fin bx[f j],
        (c ⟨f j, 0⟩ ∈ K_star \ Ax ∧ c ⟨f j, l.succ⟩ ∈ K_star \ Ax) ∨
        H.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩) := by
      intro j l
      have hfj_not : f j ∉ I_X ∪ I_K2 := (Finset.mem_sdiff.mp (hfmem j)).2
      have hBadj : B.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun t => bx[t]) (f j) l)
      have hnotX0 : c ⟨f j, 0⟩ ∉ X := fun hx =>
        hfj_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩))
      have hnotXl : c ⟨f j, l.succ⟩ ∉ X := fun hx =>
        hfj_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hx⟩))
      by_cases hKs_edge : ∃ K ∈ Ks, c ⟨f j, 0⟩ ∈ K ∧ c ⟨f j, l.succ⟩ ∈ K
      · obtain ⟨K, hKm, h0K, hlK⟩ := hKs_edge
        by_cases hEq : K = K_star
        · subst hEq
          have h0notA : c ⟨f j, 0⟩ ∉ Ax := fun hA => hBadj.2 ⟨hBadj.1, Or.inr ⟨h0K, hlK, Or.inl hA⟩⟩
          have hlnotA : c ⟨f j, l.succ⟩ ∉ Ax := fun hA => hBadj.2 ⟨hBadj.1, Or.inr ⟨h0K, hlK, Or.inr hA⟩⟩
          exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨h0K, h0notA⟩, Finset.mem_sdiff.mpr ⟨hlK, hlnotA⟩⟩
        · by_cases h1 : K ∈ Ks₁
          · exact absurd ⟨hBadj.1, Or.inl ⟨K, h1, h0K, hlK⟩⟩ hBadj.2
          · have h2 : K ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩
            exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, h2, l, h0K, hlK⟩)) hfj_not
      · push Not at hKs_edge
        exact Or.inr ⟨(delIntEdgesList_adj_iff G Ks _ _).mpr ⟨hBadj.1, fun K hKm ⟨h0, h1⟩ => hKs_edge K hKm h0 h1⟩, hnotX0, hnotXl⟩
    -- Split `Fin bx'.length` into `J_K` (center in `K* \ Ax`) and `J_H` (center outside `K* \ Ax`)!
    set J_K := (Finset.univ : Finset (Fin bx'.length)).filter (fun j => c ⟨f j, 0⟩ ∈ K_star \ Ax)
    set J_H := (Finset.univ : Finset (Fin bx'.length)).filter (fun j => c ⟨f j, 0⟩ ∉ K_star \ Ax)
    let V_K : Fin bx'.length → Finset (Fin N) := fun j =>
      ((Finset.univ : Finset (Fin (bx'[j] + 1))).image (fun l =>
        c ⟨f j, ⟨l.val, by have := hge j; omega⟩⟩)).filter (· ∈ K_star \ Ax)
    let E_H : Fin bx'.length → Finset (Sym2 (Fin N)) := fun j =>
      ((Finset.univ : Finset (Fin bx'[j])).filter (fun l =>
        H.Adj (c ⟨f j, 0⟩) (c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩))).image (fun l =>
        s(c ⟨f j, 0⟩, c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩))
    have hdisj_VK : Set.PairwiseDisjoint (↑J_K : Set (Fin bx'.length)) V_K := fun j₁ _ j₂ _ hne =>
      Finset.disjoint_left.mpr (fun _ h1 h2 => by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨l1, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨l2, _, hEq⟩
        exact hne (hfinj (congrArg Sigma.fst (c.injective hEq)).symm))
    have hdisj_EH : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin bx'.length)) : Set (Fin bx'.length)) E_H :=
      fun j₁ _ j₂ _ hne => Finset.disjoint_left.mpr (fun _ h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨l1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨l2, _, hEq⟩
        rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, _⟩
        · exact hne (hfinj (congrArg Sigma.fst (c.injective h0)).symm)
        · exact hne (hfinj (congrArg Sigma.fst (c.injective h0)).symm))
    have hV_sum : ∑ j ∈ J_K, (V_K j).card ≤ (K_star \ Ax).card := by
      rw [← Finset.card_biUnion hdisj_VK]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ _ hv => (Finset.mem_filter.mp hv).2))
    have hE_sum : ∑ j : Fin bx'.length, (E_H j).card ≤ H.edgeSet.ncard := by
      rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← Finset.card_biUnion hdisj_EH]
      refine Finset.card_le_card (Finset.biUnion_subset.mpr (fun j _ e he => ?_))
      rcases Finset.mem_image.mp he with ⟨l, hl, rfl⟩
      exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hl).2
    have hJK_per : ∀ j ∈ J_K, bx'[j] + 1 ≤ (V_K j).card + (E_H j).card := fun j hj => by
      have hc0 : c ⟨f j, 0⟩ ∈ K_star \ Ax := (Finset.mem_filter.mp hj).2
      have hL_in : (Finset.univ : Finset (Fin bx'[j])).filter (fun l =>
          c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩ ∈ K_star \ Ax) ∪
        (Finset.univ : Finset (Fin bx'[j])).filter (fun l =>
          H.Adj (c ⟨f j, 0⟩) (c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩)) = Finset.univ := by
        ext l; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases hedge j ⟨l.val, by have := hge j; omega⟩ with ⟨_, hlK⟩ | hH
        · exact Or.inl hlK
        · exact Or.inr hH
      have hVK_ge : 1 + ((Finset.univ : Finset (Fin bx'[j])).filter (fun l =>
          c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩ ∈ K_star \ Ax)).card ≤ (V_K j).card := by
        set S_l := (Finset.univ : Finset (Fin bx'[j])).filter (fun l =>
          c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩ ∈ K_star \ Ax)
        have hinj : Function.Injective (fun l : Fin bx'[j] => c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩) :=
          fun l₁ l₂ h => by
            have := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
            exact Fin.ext (by simpa using this)
        have hnot0 : c ⟨f j, 0⟩ ∉ S_l.image (fun l => c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩) := fun hm => by
          rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
          have := eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2; simp [Fin.ext_iff] at this
        have hsub : insert (c ⟨f j, 0⟩) (S_l.image (fun l => c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩)) ⊆ V_K j := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | h2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0⟩
          · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨l.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩,
              (Finset.mem_filter.mp hl).2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hinj] at hc; omega
      have hEH_eq : (E_H j).card = ((Finset.univ : Finset (Fin bx'[j])).filter (fun l =>
          H.Adj (c ⟨f j, 0⟩) (c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩))).card := by
        refine Finset.card_image_of_injective _ (fun l₁ l₂ hEq => ?_)
        rcases Sym2.eq_iff.mp hEq with ⟨_, h1⟩ | ⟨h0, _⟩
        · have := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2)
          exact Fin.ext (by simpa using this)
        · have := eq_of_heq (Sigma.ext_iff.mp (c.injective h0)).2; simp [Fin.ext_iff] at this
      have hun := Finset.card_union_le
        ((Finset.univ : Finset (Fin bx'[j])).filter (fun l => c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩ ∈ K_star \ Ax))
        ((Finset.univ : Finset (Fin bx'[j])).filter (fun l => H.Adj (c ⟨f j, 0⟩) (c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩)))
      rw [hL_in, Finset.card_univ, Fintype.card_fin] at hun; omega
    have hJH_per : ∀ j ∈ J_H, bx'[j] ≤ (E_H j).card := fun j hj => by
      have hc0 : c ⟨f j, 0⟩ ∉ K_star \ Ax := (Finset.mem_filter.mp hj).2
      have hall : ∀ l : Fin bx'[j], H.Adj (c ⟨f j, 0⟩) (c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩) := fun l =>
        (hedge j ⟨l.val, by have := hge j; omega⟩).resolve_left (fun h => hc0 h.1)
      have hflt : (Finset.univ : Finset (Fin bx'[j])).filter (fun l =>
          H.Adj (c ⟨f j, 0⟩) (c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩)) = Finset.univ := by
        ext l; simp [hall l]
      have hEH_eq : (E_H j).card = bx'[j] := by
        dsimp only [E_H]; rw [hflt, Finset.card_image_of_injective _ (fun l₁ l₂ hEq => by
          rcases Sym2.eq_iff.mp hEq with ⟨_, h1⟩ | ⟨h0, _⟩
          · have := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2)
            exact Fin.ext (by simpa using this)
          · have := eq_of_heq (Sigma.ext_iff.mp (c.injective h0)).2; simp [Fin.ext_iff] at this),
          Finset.card_univ, Fintype.card_fin]
      omega
    -- Every `j ∈ J_H` has a vertex-disjoint `H`-edge, giving a matching in `H` of size `J_H.card ≤ matchingNum H`!
    have hJH_nu : J_H.card ≤ matchingNum H := by
      have hpos : ∀ j : Fin bx'.length, 1 ≤ bx'[j] := fun j =>
        hbx.2.1 _ (List.mem_of_mem_drop (List.getElem_mem _))
      exact card_le_matchingNum_of_disj_edges J_H
        (fun j => c ⟨f j, 0⟩) (fun j => c ⟨f j, ⟨1, by have := hge j; have := hpos j; omega⟩⟩)
        (fun j hj => (hedge j ⟨0, by have := hge j; have := hpos j; omega⟩).resolve_left
          (fun h' => (Finset.mem_filter.mp hj).2 h'.1))
        (fun _ _ _ _ h => hfinj (congrArg Sigma.fst (c.injective h)))
        (fun _ _ _ _ h => hfinj (congrArg Sigma.fst (c.injective h)))
        (fun _ _ _ _ h => by
          have hsig := c.injective h
          have hj := hfinj (congrArg Sigma.fst hsig); subst hj
          have := eq_of_heq (Sigma.ext_iff.mp hsig).2; simp [Fin.ext_iff] at this)
    -- Sum over `J_K` and `J_H`!
    have hsum_JK := Finset.sum_le_sum hJK_per
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum_JK
    have hsum_JH := Finset.sum_le_sum hJH_per
    have hsum_EH_split : (∑ j ∈ J_K, (E_H j).card) + (∑ j ∈ J_H, (E_H j).card) = ∑ j : Fin bx'.length, (E_H j).card :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => c ⟨f j, 0⟩ ∈ K_star \ Ax) (fun j => (E_H j).card)
    have hsum_bx_split : (∑ j ∈ J_K, bx'[j]) + (∑ j ∈ J_H, bx'[j]) = ∑ j : Fin bx'.length, bx'[j] :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => c ⟨f j, 0⟩ ∈ K_star \ Ax) (fun j => bx'[j])
    have hcard_split : J_K.card + J_H.card = bx'.length := by
      have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin bx'.length => c ⟨f j, 0⟩ ∈ K_star \ Ax) (fun _ => (1 : ℕ))
      simpa [J_K, J_H] using h
    have hex_eq : excessSum bx' + bx'.length = ∑ j : Fin bx'.length, bx'[j] := by
      calc excessSum bx' + bx'.length
          = (∑ j : Fin bx'.length, (bx'[j] - 1)) + ∑ _j : Fin bx'.length, 1 := by simp [excessSum]
        _ = ∑ j : Fin bx'.length, (bx'[j] - 1 + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ j : Fin bx'.length, bx'[j] := Finset.sum_congr rfl (fun j _ => by
              have hpos := hbx.2.1 bx'[j] (List.mem_of_mem_drop (List.getElem_mem j.isLt)); omega)
    have hKAsdiff : (K_star \ Ax).card = 2 * w + 2 - r := by
      rw [Finset.card_sdiff_of_subset hAxK]; omega
    omega

/-! ### 2. Pure List Lower Bound for `bx.drop M` -/

/-- Antitone list lower bound: if `bx` is valid (`Pairwise (· ≥ ·)`), `bx.drop δ = b_top`,
`b' = b_top.drop M`, `c_D = countGe bx D`, `c_D ≤ δ`, and `b'` has head `≥ T + 1`, then
`excessSum (bx.drop M) + 2 * (bx.drop M).length ≥ (excessSum b' + 2 * b'.length) + (c_D - M) * (D + 1) + (δ - (c_D - M)) * (T + 2)`. -/
lemma bx_drop_excess_lower {D T M δ : ℕ} {bx b_top : List ℕ}
    (hbx : IsValidSeq bx) (hdrop : bx.drop δ = b_top)
    (hcD_le : countGe bx D ≤ δ)
    (hb'_pos : 0 < (b_top.drop M).length)
    (hb'_head : T + 1 ≤ (b_top.drop M)[0]'hb'_pos) :
    let b' := b_top.drop M
    let c_D := countGe bx D
    (excessSum b' + 2 * b'.length) + (c_D - M) * (D + 1) + (δ - (c_D - M)) * (T + 2) ≤
      excessSum (bx.drop M) + 2 * (bx.drop M).length := by
  intro b' c_D
  have hbx_len : M + δ < bx.length := by
    have h1 : b'.length = bx.length - (δ + M) := by
      dsimp only [b']; rw [← hdrop, List.drop_drop, List.length_drop]
    change 0 < b'.length at hb'_pos; omega
  have hb'_eq : bx.drop (M + δ) = b' := by
    dsimp only [b']; rw [← hdrop, List.drop_drop, Nat.add_comm]
  have hsplit : bx.drop M = (bx.drop M).take δ ++ b' := by
    rw [← hb'_eq, ← List.drop_drop, List.take_append_drop]
  set pref := (bx.drop M).take δ
  have hpref_len : pref.length = δ := by
    dsimp only [pref]; rw [List.length_take, List.length_drop]; omega
  have hex_app : ∀ L₁ L₂ : List ℕ, excessSum (L₁ ++ L₂) = excessSum L₁ + excessSum L₂ := fun L₁ L₂ => by
    unfold excessSum
    calc ∑ i : Fin (L₁ ++ L₂).length, ((L₁ ++ L₂)[i] - 1)
        = ∑ i : Fin (L₁.length + L₂.length), ((L₁ ++ L₂)[i.val]'(by rw [List.length_append]; exact i.isLt) - 1) := by
            refine Finset.sum_equiv (finCongr (List.length_append)) (fun _ => by simp) (fun i _ => by simp)
      _ = (∑ i : Fin L₁.length, ((L₁ ++ L₂)[i.val]'(by rw [List.length_append]; omega) - 1)) +
          (∑ i : Fin L₂.length, ((L₁ ++ L₂)[L₁.length + i.val]'(by rw [List.length_append]; omega) - 1)) :=
            Fin.sum_univ_add _
      _ = (∑ i : Fin L₁.length, (L₁[i] - 1)) + (∑ i : Fin L₂.length, (L₂[i] - 1)) := by
            congr 1
            · exact Finset.sum_congr rfl (fun i _ => by simp [List.getElem_append_left i.isLt])
            · exact Finset.sum_congr rfl (fun i _ => by simp [List.getElem_append_right (Nat.le_add_right ..)])
  have hpref_sum : excessSum pref + 2 * pref.length = ∑ i : Fin pref.length, (pref[i] + 1) := by
    calc excessSum pref + 2 * pref.length
        = (∑ i : Fin pref.length, (pref[i] - 1)) + ∑ _i : Fin pref.length, 2 := by simp [excessSum, Nat.mul_comm]
      _ = ∑ i : Fin pref.length, (pref[i] - 1 + 2) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin pref.length, (pref[i] + 1) := Finset.sum_congr rfl (fun i _ => by
            have hmem : pref[i] ∈ bx := List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem _))
            have hpos := hbx.2.1 _ hmem; omega)
  have hbx_head_eq : bx[M + δ]'hbx_len = b'[0]'hb'_pos := by
    have h1 : (bx.drop (M + δ))[0]'(by rw [hb'_eq]; exact hb'_pos) = b'[0]'hb'_pos := by
      simp [hb'_eq]
    rw [List.getElem_drop] at h1; simpa using h1
  have hpref_ge_T1 : ∀ i : Fin pref.length, T + 1 ≤ pref[i] := fun i => by
    have h1 : pref[i] = bx[M + i.val]'(by omega) := by
      have ht : pref[i] = (bx.drop M)[i.val]'(by rw [List.length_drop]; omega) := List.getElem_take
      rw [ht, List.getElem_drop]
    rw [h1]
    have hanti := List.pairwise_iff_getElem.mp hbx.2.2 (M + i.val) (M + δ) (by omega) hbx_len (by omega)
    change T + 1 ≤ b'[0]'hb'_pos at hb'_head
    omega
  have hpref_ge_D : ∀ i : Fin pref.length, i.val < c_D - M → D ≤ pref[i] := fun i hi => by
    have h1 : pref[i] = bx[M + i.val]'(by omega) := by
      have ht : pref[i] = (bx.drop M)[i.val]'(by rw [List.length_drop]; omega) := List.getElem_take
      rw [ht, List.getElem_drop]
    rw [h1]
    exact (getElem_ge_iff_lt_countGe hbx.2.2 (by omega) D).mpr (by omega)
  have hpref_lb : (c_D - M) * (D + 1) + (δ - (c_D - M)) * (T + 2) ≤ ∑ i : Fin pref.length, (pref[i] + 1) := by
    set S_hi := (Finset.univ : Finset (Fin pref.length)).filter (fun i => i.val < c_D - M)
    set S_lo := (Finset.univ : Finset (Fin pref.length)).filter (fun i => ¬ i.val < c_D - M)
    have hShi_card : S_hi.card = c_D - M := by
      have hle : c_D - M ≤ pref.length := by omega
      have hbij : S_hi = (Finset.univ : Finset (Fin (c_D - M))).map (Fin.castLEEmb hle) := by
        ext i; simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castLEEmb_apply]
        exact ⟨fun h => ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hSlo_card : S_lo.card = δ - (c_D - M) := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin pref.length))
        (fun i => i.val < c_D - M) (fun _ => (1 : ℕ))
      have h1 : S_hi.card + S_lo.card = pref.length := by simpa [S_hi, S_lo] using h
      omega
    have hsplit_s := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin pref.length))
      (fun i => i.val < c_D - M) (fun i => pref[i] + 1)).symm
    have h1 : S_hi.card * (D + 1) ≤ ∑ i ∈ S_hi, (pref[i] + 1) := by
      calc S_hi.card * (D + 1) = ∑ _i ∈ S_hi, (D + 1) := by simp
        _ ≤ ∑ i ∈ S_hi, (pref[i] + 1) := Finset.sum_le_sum (fun i hi => by
            have := hpref_ge_D i (Finset.mem_filter.mp hi).2; omega)
    have h2 : S_lo.card * (T + 2) ≤ ∑ i ∈ S_lo, (pref[i] + 1) := by
      calc S_lo.card * (T + 2) = ∑ _i ∈ S_lo, (T + 2) := by simp
        _ ≤ ∑ i ∈ S_lo, (pref[i] + 1) := Finset.sum_le_sum (fun i _ => by have := hpref_ge_T1 i; omega)
    rw [hsplit_s]; change _ ≤ (∑ i ∈ S_hi, (pref[i] + 1)) + (∑ i ∈ S_lo, (pref[i] + 1))
    rw [hShi_card] at h1; rw [hSlo_card] at h2; omega
  rw [hsplit, hex_app, List.length_append]
  omega

/-! ### 3. Pure `ℕ`/`ℤ` Arithmetic Closure for `No-ν` (`5 ≤ D`) -/

/-- Pure `ℤ` helper for `14 ≤ D` (`No-ν`): `3 * T * h1 + h2` closes ALL `14 ≤ D` to `∞`! -/
private lemma gap2_k0_nonu_arith_ge14 {D T w z bstar save_D Y : ℤ}
    (hT : 7 ≤ T) (hD1 : 2 * T ≤ D) (_hD2 : D ≤ 2 * T + 1)
    (hb : 3 * bstar ≤ D - 1) (_hb0 : 0 ≤ bstar) (hw : D + 1 ≤ w) (hz : 1 ≤ z)
    (hsz : 1208 * w ≤ 3000 * save_D + 3000 * z + 896 + 605 * bstar)
    (h1 : Y ≤ 2 * z * T + (z + 1) * (D - 2 - T) + bstar)
    (h2 : 2 * (T + 1) * Y ≤ 2 * (z + 1) * (D - 2 - T) + 2 * bstar +
      (T - 1) * (w + z + 2 + bstar) + (T + 1) * (w + z + 2)) :
    Y ≤ D * z + D + save_D := by
  by_contra hgt; push Not at hgt
  have ha := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ 3000 * (3 * T) by linarith)
  have hb' := mul_le_mul_of_nonneg_left h2 (show (0 : ℤ) ≤ 3000 by norm_num)
  have hc := mul_le_mul_of_nonneg_left
    (show 3000 * D * z + 3000 * D + (1208 * w - 3000 * z - 896 - 605 * bstar) + 3000 ≤ 3000 * Y by linarith)
    (show (0 : ℤ) ≤ 5 * T + 2 by linarith)
  have hdz : (z - 1) * (3000 * (3 * T) * (T + D - 2) + 3000 * (2 * D - 4) - (5 * T + 2) * (3000 * D - 3000)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
  have hdw : (w - (D + 1)) * (3000 * (2 * T) - 1208 * (5 * T + 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hbase : 3000 * (3 * T) * (2 * T + 2 * (D - 2 - T) + bstar) +
      3000 * (4 * (D - 2 - T) + 2 * bstar + (T - 1) * (D + 4 + bstar) + (T + 1) * (D + 4)) <
      (5 * T + 2) * (3000 * D + 3000 * D + (1208 * (D + 1) - 3000 - 896 - 605 * bstar) + 3000) := by
    nlinarith
  have halg : 3000 * (3 * T) * (2 * z * T + (z + 1) * (D - 2 - T) + bstar) +
      3000 * (2 * (z + 1) * (D - 2 - T) + 2 * bstar + (T - 1) * (w + z + 2 + bstar) + (T + 1) * (w + z + 2)) -
      (5 * T + 2) * (3000 * D * z + 3000 * D + (1208 * w - 3000 * z - 896 - 605 * bstar) + 3000) =
      (z - 1) * (3000 * (3 * T) * (T + D - 2) + 3000 * (2 * D - 4) - (5 * T + 2) * (3000 * D - 3000)) +
      (w - (D + 1)) * (3000 * (2 * T) - 1208 * (5 * T + 2)) +
      (3000 * (3 * T) * (2 * T + 2 * (D - 2 - T) + bstar) +
       3000 * (4 * (D - 2 - T) + 2 * bstar + (T - 1) * (D + 4 + bstar) + (T + 1) * (D + 4)) -
       (5 * T + 2) * (3000 * D + 3000 * D + (1208 * (D + 1) - 3000 - 896 - 605 * bstar) + 3000)) := by ring
  linarith

/-- Pure `ℕ` arithmetic helper for `13 ≤ D` (`No-ν`). -/
private lemma gap2_k0_nonu_arith_ge13 {D w bstar z d dom_val save_D Y : ℕ}
    (hD13 : 13 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) (hz1 : 1 ≤ z) (hd : d ≤ 2 * z)
    (hI1 : Y ≤ 2 * z * (D / 2 - 1) + (z + 1) * (D - 2 - D / 2) + bstar + d)
    (hI2 : (D / 2 + 1) * Y ≤ 2 * (z + 1) * (D - 2 - D / 2) + 2 * bstar +
      (D / 2 - 1) * (w + z + 2 + bstar) + (D / 2 + 1) * d)
    (hI3_0 : Y + d ≤ w + z + 2)
    (hsave_dom : w - z ≤ dom_val + gap2Q w bstar D + save_D)
    (hd10 : 1000 * dom_val ≤ 572 * w + 286 + 170 * bstar)
    (hd14 : 14 ≤ D → 1000 * dom_val ≤ 464 * w + 232 + 135 * bstar) :
    Y ≤ D * z + D + save_D := by
  set T := D / 2
  have hq_mul : (D + 1) * gap2Q w bstar D ≤ 2 * w + 1 + bstar := by
    unfold gap2Q; rw [mul_comm]; exact Nat.div_mul_le_self (2 * w + 1 + bstar) (D + 1)
  by_cases hD14 : 14 ≤ D
  · have hdom14 := hd14 hD14
    have hq15 : 15 * gap2Q w bstar D ≤ 2 * w + 1 + bstar := by
      have h1 := Nat.mul_le_mul_right (gap2Q w bstar D) (show 15 ≤ D + 1 by omega); omega
    have hsave_3000 : 1208 * w ≤ 3000 * save_D + 3000 * z + 896 + 605 * bstar := by
      have h1 : 3000 * (dom_val + gap2Q w bstar D) ≤ 1792 * w + 896 + 605 * bstar := by omega
      omega
    have h1_nat : Y ≤ 2 * z * T + (z + 1) * (D - 2 - T) + bstar := by
      have h2zT : 2 * z * (T - 1) + 2 * z = 2 * z * T := by
        calc 2 * z * (T - 1) + 2 * z = 2 * z * ((T - 1) + 1) := by ring
          _ = 2 * z * T := by congr 1; omega
      omega
    have h2_nat : 2 * (T + 1) * Y ≤ 2 * (z + 1) * (D - 2 - T) + 2 * bstar +
        (T - 1) * (w + z + 2 + bstar) + (T + 1) * (w + z + 2) := by
      have hmul := Nat.mul_le_mul_left (T + 1) hI3_0; linarith
    have h1_c : ((D - 2 - T : ℕ) : ℤ) = (D : ℤ) - 2 - T := by omega
    have h2_c : ((T - 1 : ℕ) : ℤ) = (T : ℤ) - 1 := by omega
    have h1z : (Y : ℤ) ≤ 2 * z * T + (z + 1) * (D - 2 - T) + bstar := by
      zify at h1_nat; rw [h1_c] at h1_nat; exact h1_nat
    have h2z : 2 * ((T : ℤ) + 1) * Y ≤ 2 * (z + 1) * (D - 2 - T) + 2 * bstar +
        (T - 1) * (w + z + 2 + bstar) + (T + 1) * (w + z + 2) := by
      zify at h2_nat; rw [h1_c, h2_c] at h2_nat; exact h2_nat
    have hres := gap2_k0_nonu_arith_ge14 (D := D) (T := T) (w := w) (z := z) (bstar := bstar)
      (save_D := save_D) (Y := Y) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by exact_mod_cast hsave_3000) h1z h2z
    exact_mod_cast hres
  · have hDeq : D = 13 := by omega
    subst hDeq; norm_num at hI1 hI2 hq_mul hw hb; omega

/-- Pure `ℕ` arithmetic helper for `6 ≤ D ≤ 12` (`δ ≥ s'`). -/
private lemma gap2_k0_nonu_arith_6_12_small {D w bstar z d save_D Y : ℕ}
    (hD6 : 6 ≤ D) (hD12 : D ≤ 12) (hw : D + 1 ≤ w)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (_hz1 : 1 ≤ z) (hzw : z < w) (hd : d ≤ 2 * z)
    (hI1 : Y ≤ 2 * z * (D / 2 - 1) + (z + 1) * (D - 2 - D / 2) + bstar + d)
    (hI2 : (D / 2 + 1) * Y ≤ 2 * (z + 1) * (D - 2 - D / 2) + 2 * bstar +
      (D / 2 - 1) * (w + z + 2 + bstar) + (D / 2 + 1) * d)
    (hI3_0 : Y + d ≤ w + z + 2)
    (hsmall : w - z ≤ gap2Q w bstar D + save_D) :
    Y ≤ D * z + D + save_D := by
  have hq_mul : (D + 1) * gap2Q w bstar D ≤ 2 * w + 1 + bstar := by
    unfold gap2Q; rw [mul_comm]; exact Nat.div_mul_le_self (2 * w + 1 + bstar) (D + 1)
  interval_cases hDeq : D <;>
    (subst hDeq; (try have := hb7 (by omega)); norm_num at hI1 hI2 hq_mul hw hb; omega)

/-- Pure `ℕ` arithmetic helper for `6 ≤ D ≤ 12` (`δ < s'`, `c_D ≤ M`). -/
private lemma gap2_k0_nonu_arith_6_12_cm {D w bstar z d dom_val save_D Y M δ : ℕ}
    (hD6 : 6 ≤ D) (hD12 : D ≤ 12) (hw : D + 1 ≤ w)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (_hz1 : 1 ≤ z) (hzw : z < w) (hd : d ≤ 2 * z)
    (hI1 : Y ≤ 2 * z * (D / 2 - 1) + (z + 1) * (D - 2 - D / 2) + bstar + d)
    (hI2 : (D / 2 + 1) * Y ≤ 2 * (z + 1) * (D - 2 - D / 2) + 2 * bstar +
      (D / 2 - 1) * (w + z + 2 + bstar) + (D / 2 + 1) * d)
    (hI3 : Y + d + δ * (D / 2 + 1) ≤ w + z + 2)
    (hdom_sum : w - z ≤ M + δ + dom_val) (hsave_M : M ≤ save_D)
    (hdom : 1000 * dom_val ≤ (if D = 6 then 736 else if D = 7 then 702 else if D = 8 then 652 else
        if D = 9 then 614 else if D = 12 then 510 else 572) * w +
      (if D = 6 then 368 else if D = 7 then 351 else if D = 8 then 326 else
        if D = 9 then 307 else if D = 12 then 255 else 286) +
      (if D = 6 then 45 else if D = 7 then 134 else if D = 8 then 134 else
        if D = 9 then 140 else if D = 12 then 140 else 170) * bstar) :
    Y ≤ D * z + D + save_D := by
  interval_cases hDeq : D <;>
    (subst hDeq; (try have := hb7 (by omega)); norm_num at hI1 hI2 hI3 hdom hw hb; omega)

/-- Pure `ℕ` arithmetic helper for `6 ≤ D ≤ 12` (`δ < s'`, `M < c_D`). -/
private lemma gap2_k0_nonu_arith_6_12_mc {D w bstar z d dom_val save_D Y M r u : ℕ}
    (hD6 : 6 ≤ D) (hD12 : D ≤ 12) (hw : D + 1 ≤ w)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (_hz1 : 1 ≤ z) (hzw : z < w) (hd : d ≤ 2 * z)
    (hI1 : Y ≤ 2 * z * (D / 2 - 1) + (z + 1) * (D - 2 - D / 2) + bstar + d)
    (hI2 : (D / 2 + 1) * Y ≤ 2 * (z + 1) * (D - 2 - D / 2) + 2 * bstar +
      (D / 2 - 1) * (w + z + 2 + bstar) + (D / 2 + 1) * d)
    (hI3 : Y + d + r * D + (M + u) * (D / 2 + 1) ≤ w + z + 2)
    (hdom_mu : w - z ≤ 2 * M + r + u + dom_val) (hsave_mu : M + u ≤ save_D)
    (hdom : 1000 * dom_val ≤ (if D = 6 then 736 else if D = 7 then 702 else if D = 8 then 652 else
        if D = 9 then 614 else if D = 12 then 510 else 572) * w +
      (if D = 6 then 368 else if D = 7 then 351 else if D = 8 then 326 else
        if D = 9 then 307 else if D = 12 then 255 else 286) +
      (if D = 6 then 45 else if D = 7 then 134 else if D = 8 then 134 else
        if D = 9 then 140 else if D = 12 then 140 else 170) * bstar) :
    Y ≤ D * z + D + save_D := by
  interval_cases hDeq : D <;>
    (subst hDeq; (try have := hb7 (by omega)); norm_num at hI1 hI2 hI3 hdom hw hb; omega)

/-- Single-call domination band wrapper for `6 ≤ D ≤ 12`. -/
private lemma domNumOn_band_6_12 {N D w bstar : ℕ} (hD6 : 6 ≤ D) (hD12 : D ≤ 12)
    {G : SimpleGraph (Fin N)} {K_star : Finset (Fin N)}
    (hK : OddDegDComp G D K_star) (hK_div : K_star.card / 2 = w)
    (hK_bstar : bdryDef G D K_star = bstar)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) :
    1000 * domNumOn G K_star ≤ (if D = 6 then 736 else if D = 7 then 702 else if D = 8 then 652 else
        if D = 9 then 614 else if D = 12 then 510 else 572) * w +
      (if D = 6 then 368 else if D = 7 then 351 else if D = 8 then 326 else
        if D = 9 then 307 else if D = 12 then 255 else 286) +
      (if D = 6 then 45 else if D = 7 then 134 else if D = 8 then 134 else
        if D = 9 then 140 else if D = 12 then 140 else 170) * bstar := by
  by_cases h6 : D = 6
  · subst h6
    have h := domNumOn_oddDegDComp_D6 hK (by rw [hK_bstar]; exact hb7 (by omega))
    rw [hK_div, hK_bstar] at h; simpa using h
  · have hbands := domNumOn_oddDegDComp_bands hK (by rw [hK_bstar]; exact hb)
      (fun h7' => by rw [hK_bstar]; exact hb7 h7')
    interval_cases hDeq : D
    · omega
    · have h := hbands.2.1 (by omega); rw [hK_div, hK_bstar] at h; simpa using h
    · have h := hbands.2.2.1 (by omega); rw [hK_div, hK_bstar] at h; simpa using h
    · have h := hbands.2.2.2.1 (by omega); rw [hK_div, hK_bstar] at h; simpa using h
    · have h := hbands.2.2.2.2.1 (by omega); rw [hK_div, hK_bstar] at h; simpa using h
    · have h := hbands.2.2.2.2.1 (by omega); rw [hK_div, hK_bstar] at h; simpa using h
    · have h := hbands.2.2.2.2.2.1 (by omega); rw [hK_div, hK_bstar] at h; simpa using h

/-- Single-call domination band wrapper for `13 ≤ D`. -/
private lemma domNumOn_band_ge13 {N D w bstar : ℕ} (hD13 : 13 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star : Finset (Fin N)}
    (hK : OddDegDComp G D K_star) (hK_div : K_star.card / 2 = w)
    (hK_bstar : bdryDef G D K_star = bstar)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) :
    (1000 * domNumOn G K_star ≤ 572 * w + 286 + 170 * bstar) ∧
    (14 ≤ D → 1000 * domNumOn G K_star ≤ 464 * w + 232 + 135 * bstar) := by
  have hbands := domNumOn_oddDegDComp_bands hK (by rw [hK_bstar]; exact hb)
    (fun h7' => by rw [hK_bstar]; exact hb7 h7')
  refine ⟨?_, fun h14 => ?_⟩
  · have h := hbands.2.2.2.2.1 (by omega); rw [hK_div, hK_bstar] at h; exact h
  · have h := hbands.2.2.2.2.2.2.1 h14; rw [hK_div, hK_bstar] at h; exact h

/-- Helper: when `b'` is antitone with `1 ≤ x` and `b'[0] ≤ T`,
`excessSum b' + b'.length ≤ (excessSum (b'.drop k) + (b'.drop k).length) + k * T`. -/
private lemma excessSum_add_len_le_drop_add_mul {b' : List ℕ} {k T : ℕ}
    (hpos : ∀ x ∈ b', 1 ≤ x) (hanti : b'.Pairwise (· ≥ ·))
    (hhead : ∀ h : 0 < b'.length, b'[0]'h ≤ T) :
    excessSum b' + b'.length ≤ (excessSum (b'.drop k) + (b'.drop k).length) + k * T := by
  have hex_app : ∀ L₁ L₂ : List ℕ, excessSum (L₁ ++ L₂) = excessSum L₁ + excessSum L₂ := fun L₁ L₂ => by
    unfold excessSum
    calc ∑ i : Fin (L₁ ++ L₂).length, ((L₁ ++ L₂)[i] - 1)
        = ∑ i : Fin (L₁.length + L₂.length), ((L₁ ++ L₂)[i.val]'(by rw [List.length_append]; exact i.isLt) - 1) :=
            Finset.sum_equiv (finCongr (List.length_append)) (fun _ => by simp) (fun i _ => by simp)
      _ = (∑ i : Fin L₁.length, ((L₁ ++ L₂)[i.val]'(by rw [List.length_append]; omega) - 1)) +
          (∑ i : Fin L₂.length, ((L₁ ++ L₂)[L₁.length + i.val]'(by rw [List.length_append]; omega) - 1)) :=
            Fin.sum_univ_add _
      _ = (∑ i : Fin L₁.length, (L₁[i] - 1)) + (∑ i : Fin L₂.length, (L₂[i] - 1)) := by
            congr 1
            · exact Finset.sum_congr rfl (fun i _ => by simp [List.getElem_append_left i.isLt])
            · exact Finset.sum_congr rfl (fun i _ => by simp [List.getElem_append_right (Nat.le_add_right ..)])
  set L := b'.take k
  have hsplit : b' = L ++ b'.drop k := (List.take_append_drop k b').symm
  have hL_len : L.length ≤ k := List.length_take_le k b'
  have hL_le : ∀ i : Fin L.length, L[i] ≤ T := fun i => by
    have hi_lt : i.val < b'.length := by
      have h1 : L.length = min k b'.length := List.length_take
      omega
    have h1 : L[i] = b'[i.val]'hi_lt := List.getElem_take
    rw [h1]
    have hbpos : 0 < b'.length := by omega
    by_cases hi0 : i.val = 0
    · simp [hi0]; exact hhead hbpos
    · have := List.pairwise_iff_getElem.mp hanti 0 i.val hbpos hi_lt (by omega)
      have := hhead hbpos; omega
  have htake : excessSum L + L.length ≤ L.length * T := by
    calc excessSum L + L.length
        = (∑ i : Fin L.length, (L[i] - 1)) + ∑ _i : Fin L.length, 1 := by simp [excessSum]
      _ = ∑ i : Fin L.length, (L[i] - 1 + 1) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ _i : Fin L.length, T := Finset.sum_le_sum (fun i _ => by
            have := hpos L[i] (List.mem_of_mem_take (List.getElem_mem i.isLt))
            have := hL_le i; omega)
      _ = L.length * T := by simp
  have hmul : L.length * T ≤ k * T := Nat.mul_le_mul_right T hL_len
  conv_lhs => rw [hsplit, hex_app, List.length_append]
  omega

/-- Regime 3 (`6 ≤ D ≤ 12`) dispatch for `No-ν` `Both Fit` (`M_a = D - 1`). -/
private lemma gap2_k0_nonu_regime3 {N D w bstar save_D Y d z : ℕ}
    {G : SimpleGraph (Fin N)}
    (hD6 : 6 ≤ D) (hD12 : D ≤ 12) (hw : D + 1 ≤ w)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (hz1 : 1 ≤ z) (hz_lt : z < w) (hd : d ≤ 2 * z)
    {a b ax bx : List ℕ} (hax : IsValidSeq ax) (hbx : IsValidSeq bx)
    (hArr_x : Arrows G (starForestL ax) (starForestL bx))
    {δ : ℕ} (hax_drop : a.drop δ = ax) (hbx_drop : bx.drop δ = b)
    (hbxD : 1 ≤ countGe bx D) (hcD_le : countGe bx D ≤ δ)
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hK_odd : K_star.card = 2 * w + 1)
    (hK_bstar : bdryDef G D K_star = bstar)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (ha_len_eq : a.length = (∑ K ∈ Ks₁, K.card / 2) + (w - z))
    (hb'_pos : 0 < (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hb'_head : D / 2 + 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card))[0]'hb'_pos)
    (hYd_le : (Y + d) + ((deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard +
      matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X)) ≤
      excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hsave_def : (∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card +
      (w - z) - (ax.length + countGe bx D) ≤ save_D)
    (hY_I1 : Y ≤ 2 * z * (D / 2 - 1) + (z + 1) * (D - 2 - D / 2) + bstar + d)
    (hY_I2 : (D / 2 + 1) * Y ≤ 2 * (z + 1) * (D - 2 - D / 2) + 2 * bstar +
      (D / 2 - 1) * (w + z + 2 + bstar) + (D / 2 + 1) * d)
    (hI3_0 : Y + d ≤ w + z + 2) :
    Y ≤ D * z + D + save_D := by
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
  set M := W₂ + X.card
  set b' := b.drop M
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hK_div : K_star.card / 2 = w := by omega
  have hax_len_eq : ax.length = a.length - δ := by rw [← hax_drop, List.length_drop]
  by_cases hsmall_ax : ax.length ≤ W₁
  · have hsmall : w - z ≤ gap2Q w bstar D + save_D := by
      by_cases hD6eq : D = 6
      · subst hD6eq
        have h6 := shiftFam_k0_D_Cb_D6_small_ax hax hbx hArr_x hdisj hcomp (fun K hKm => hbdry7 K hKm (by omega))
          hbdry_deg hK hK_div hKs₁ hH_deg hsmall_ax
        change ax.length + countGe bx 6 - 1 ≤ W₁ + W₂ + X.card + gap2Q w (bdryDef G 6 K_star) 6 - 1 at h6
        rw [hK_bstar] at h6
        have hpos : 2 ≤ ax.length + countGe bx 6 := by have := isValidSeq_length_pos hax; omega
        omega
      · have h7 := shiftFam_k0_D_Cb_small_ax_ge7 (by omega) hax hbx hArr_x hdisj hcomp hbdry_le hbdry7
          hbdry_deg hK hK_div hKs₁ hH_deg hsmall_ax
        change ax.length + countGe bx D - 1 ≤ W₁ + W₂ + X.card + gap2Q w (bdryDef G D K_star) D - 1 at h7
        rw [hK_bstar] at h7
        have hpos : 2 ≤ ax.length + countGe bx D := by have := isValidSeq_length_pos hax; omega
        omega
    exact gap2_k0_nonu_arith_6_12_small hD6 hD12 hw hb hb7 hz1 hz_lt hd hY_I1 hY_I2 hI3_0 hsmall
  · push Not at hsmall_ax
    set r := ax.length - W₁
    have hr1 : 1 ≤ r := by omega
    have hrw : r ≤ w := by omega
    have hax_len : ax.length = W₁ + r := by omega
    have hdom_ax := arrows_dom_ax_upper (by omega) hax hbx hArr_x hbxD hdisj hcomp hbdry_le hK hKs₁ hH_deg
    have hvb := ax_bx_star_vertex_bound hax hbx hArr_x hK hK_odd hKs₁ (X := X) hr1 hrw hax_len
    have hlow := bx_drop_excess_lower (D := D) (T := D / 2) (M := M) (δ := δ) hbx hbx_drop hcD_le hb'_pos hb'_head
    have hdom_band := domNumOn_band_6_12 hD6 hD12 (hcomp K_star hK) hK_div hK_bstar hb hb7
    have hdom_sum : w - z ≤ M + δ + domNumOn G K_star := by
      change ax.length ≤ W₁ + W₂ + X.card + domNumOn G K_star at hdom_ax; omega
    have hI3_all : Y + d + (countGe bx D - M) * D + (δ - (countGe bx D - M)) * (D / 2 + 1) ≤ w + z + 2 := by
      change excessSum (bx.drop M) + 2 * (bx.drop M).length ≤ (2 * w + 2 - r) + H.edgeSet.ncard + matchingNum H at hvb
      change (excessSum b' + 2 * b'.length) + (countGe bx D - M) * (D + 1) +
        (δ - (countGe bx D - M)) * (D / 2 + 2) ≤ excessSum (bx.drop M) + 2 * (bx.drop M).length at hlow
      change (Y + d) + (H.edgeSet.ncard + matchingNum H) ≤ excessSum b' + 2 * b'.length at hYd_le
      have hmul_c : (countGe bx D - M) * (D + 1) = (countGe bx D - M) * D + (countGe bx D - M) := by ring
      have hmul_d : (δ - (countGe bx D - M)) * (D / 2 + 2) = (δ - (countGe bx D - M)) * (D / 2 + 1) + (δ - (countGe bx D - M)) := by ring
      have h2w : 2 * w + 2 - r = w + z + 2 + δ := by omega
      rw [h2w] at hvb; omega
    by_cases hcm : countGe bx D ≤ M
    · have h0 : countGe bx D - M = 0 := by omega
      rw [h0, Nat.zero_mul, add_zero, Nat.sub_zero] at hI3_all
      exact gap2_k0_nonu_arith_6_12_cm hD6 hD12 hw hb hb7 hz1 hz_lt hd hY_I1 hY_I2 hI3_all
        hdom_sum (by omega) hdom_band
    · set rc := countGe bx D - M
      set u := δ - countGe bx D
      have hsub : δ - rc = M + u := by omega
      rw [hsub] at hI3_all
      exact gap2_k0_nonu_arith_6_12_mc hD6 hD12 hw hb hb7 hz1 hz_lt hd hY_I1 hY_I2 hI3_all
        (by omega) (by omega) hdom_band

/-! ### 4. Wired `No-ν` Extreme `Both Fit` (`M_a = D - 1`) Closure -/

/-- **Wired `No-ν` Extreme `Both Fit` (`M_a = D - 1`, `D ∈ C_b` at `(1, D)`) Closure**:
Handles the case `matchingNum H < min s' t'` at `M_a = D - 1` unconditionally for ALL `5 ≤ D`! -/
theorem gap2_k0_both_fit_Ma_max_nonu_close {N D w a₁ b₁ bstar bonus save_D : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (ha₁ : 3 ≤ a₁) (_hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1)
    {a b ax bx : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hax : IsValidSeq ax) (hbx : IsValidSeq bx)
    (ha3 : 3 ≤ a[0]'(isValidSeq_length_pos ha))
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hArr_x : Arrows G (starForestL ax) (starForestL bx))
    {δ : ℕ} (hax_drop : a.drop δ = ax) (hbx_drop : bx.drop δ = b)
    (hbxD : 1 ≤ countGe bx D) (hcD_le : countGe bx D ≤ δ)
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hK_odd : K_star.card = 2 * w + 1)
    (hK_bstar : bdryDef G D K_star = bstar)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (hb_le : ∀ y ∈ b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card), y ≤ b₁)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hnonu : matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X) ≤
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hbonus_cg : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (D - 1) ≤ bonus)
    (hsave_def : (∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card +
      (a.drop (∑ K ∈ Ks₁, K.card / 2)).length - (ax.length + countGe bx D) ≤ save_D) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    D * a'.length + (excessSum b' + b'.length) - D - save_D ≤ D * w + H.edgeSet.ncard + bonus := by
  intro W₁ W₂ a' b' H
  change a'.length ≤ w at hs
  change 1 ≤ a'.length at hs_pos
  change 1 ≤ b'.length at ht_pos
  change matchingNum H ≤ b'.length at hnonu
  change countGe b' (D - 1) ≤ bonus at hbonus_cg
  change W₁ + W₂ + X.card + a'.length - (ax.length + countGe bx D) ≤ save_D at hsave_def
  set M := W₂ + X.card
  set z := w - a'.length
  set T := D / 2
  have hK_div : K_star.card / 2 = w := by omega
  have hK_odd_div : K_star.card = 2 * (K_star.card / 2) + 1 := by omega
  have hKs₁_odd : ∀ K ∈ Ks₁, K.card = 2 * (K.card / 2) + 1 := fun K hK1 => by
    have hKm : K ∈ Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁ hK1))
    have := oddDegDComp_card_eq (hcomp K hKm); omega
  have hs_eq : a'.length = w - z := by omega
  have hz_lt : z < w := by omega
  have hK_bdry : ∑ v ∈ K_star, (delIntEdgesList G Ks).degree v ≤ bstar := by
    rw [← hK_bstar]; exact hbdry_deg K_star hK
  -- Case 1: `z = 0` (`a'.length = w`) → `super_isolation_k0_p2z` closes immediately!
  by_cases hz0 : z = 0
  · have hsup := (super_isolation_k0_p2z ha hb_val ha3 hArr hdisj hK hK_odd_div hKs₁ hKs₁_odd (X := X)
      (z := 0) hs_pos (by change a'.length = K_star.card / 2 - 0; omega) (by omega)).1
    change excessSum (b'.drop (2 * 0)) + (b'.drop (2 * 0)).length ≤ H.edgeSet.ncard at hsup
    rw [Nat.mul_zero, List.drop_zero] at hsup
    have : D * a'.length = D * w := by rw [show a'.length = w by omega]
    omega
  -- Now `1 ≤ z < w`!
  have hz1 : 1 ≤ z := by omega
  have hsup := super_isolation_k0_p2z ha hb_val ha3 hArr hdisj hK hK_odd_div hKs₁ hKs₁_odd (X := X)
    (z := z) hs_pos (by change a'.length = K_star.card / 2 - z; omega) (by omega)
  -- Case 2: `b'[0] ≤ T` → `super_isolation_k0_p2z.1` gives `excessSum b' + b'.length ≤ H.edgeSet.ncard + 2 * z * T`!
  have hb'_pos : 0 < b'.length := by omega
  by_cases hhead : b'[0]'hb'_pos ≤ T
  · have hsup1 : excessSum (b'.drop (2 * z)) + (b'.drop (2 * z)).length ≤ H.edgeSet.ncard := hsup.1
    have htake := excessSum_add_len_le_drop_add_mul (b' := b') (k := 2 * z) (T := T)
      (fun x hx => hb_val.2.1 x (List.mem_of_mem_drop hx)) hb_val.2.2.drop (fun _ => hhead)
    have hDz : D * a'.length + D * z = D * w := by rw [← Nat.mul_add]; congr 1; omega
    have h2zT : 2 * z * T ≤ D * z := by
      have h2T : 2 * T ≤ D := Nat.mul_div_le D 2
      have := Nat.mul_le_mul_right z h2T; linarith
    omega
  -- Now `T + 1 ≤ b'[0]`!
  push Not at hhead
  have hd_le_2z : b'.length - matchingNum H ≤ 2 * z := by
    by_cases hbd_pos : 0 < (b'.drop (2 * z)).length
    · obtain ⟨c₁⟩ := hsup.2.2 hbd_pos
      have hbd_val : IsValidSeq (b'.drop (2 * z)) :=
        ⟨List.ne_nil_of_length_pos hbd_pos,
         fun x hx => hb_val.2.1 x (List.mem_of_mem_drop (List.mem_of_mem_drop hx)),
         hb_val.2.2.drop.drop⟩
      have hnu_ge : (b'.drop (2 * z)).length ≤ matchingNum H := length_le_matchingNum_of_copy hbd_val c₁
      rw [List.length_drop] at hnu_ge; omega
    · rw [List.length_drop] at hbd_pos; omega
  set d := b'.length - matchingNum H
  have hmc := maxCut_kstar_combined_bounds (b_max := D - 1) hD ha hb_val hArr hK hK_odd
    (fun v hv => le_of_eq ((hcomp K_star hK).hdeg_G v hv)) hK_bdry hKs₁ (X := X)
    hs_pos hs_eq hz_lt (fun y hy => le_trans (hb_le y hy) (by omega)) hsup.2.2
  have hmc1 : matchingNum H + excessSum b' ≤ H.edgeSet.ncard + 2 * z * (T - 1) +
      (z + 1) * (D - 2 - T) + countGe b' (D - 1) + bstar := by
    have h := hmc.1; omega
  have hmc2 : (T + 1) * (matchingNum H + excessSum b') ≤ (T + 1) * H.edgeSet.ncard +
      2 * (z + 1) * (D - 2 - T) + 2 * countGe b' (D - 1) + 2 * bstar + (T - 1) * (w + z + 2 + bstar) := by
    have h := hmc.2; omega
  set Y := (excessSum b' + b'.length) - (H.edgeSet.ncard + bonus)
  have hY_I1 : Y ≤ 2 * z * (T - 1) + (z + 1) * (D - 2 - T) + bstar + d := by omega
  have hY_I2 : (T + 1) * Y ≤ 2 * (z + 1) * (D - 2 - T) + 2 * bstar +
      (T - 1) * (w + z + 2 + bstar) + (T + 1) * d := by
    by_cases hle : excessSum b' + b'.length ≤ H.edgeSet.ncard + bonus
    · have hY0 : Y = 0 := by omega
      rw [hY0, mul_zero]; exact Nat.zero_le _
    · have hmul1 : (T + 1) * (b'.length + excessSum b') ≤
          (T + 1) * (matchingNum H + excessSum b') + (T + 1) * d := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (T + 1) (by omega)
      have hadd : Y + (H.edgeSet.ncard + bonus) = excessSum b' + b'.length := by omega
      have hm : (T + 1) * Y + (T + 1) * H.edgeSet.ncard + (T + 1) * bonus = (T + 1) * (b'.length + excessSum b') := by
        calc (T + 1) * Y + (T + 1) * H.edgeSet.ncard + (T + 1) * bonus
            = (T + 1) * (Y + (H.edgeSet.ncard + bonus)) := by ring
          _ = (T + 1) * (b'.length + excessSum b') := by rw [hadd, add_comm (excessSum b')]
      have h2b : 2 * bonus ≤ (T + 1) * bonus := Nat.mul_le_mul_right bonus (by omega)
      omega
  -- `(I3_0)` from `ax_bx_star_vertex_bound` applied to `(a, b)` itself (`r = a'.length = w - z`)!
  have hI3_0 : Y + d ≤ w + z + 2 := by
    have ha_len : a.length = W₁ + a'.length := by
      have : a'.length = a.length - W₁ := List.length_drop; omega
    have hvb := ax_bx_star_vertex_bound ha hb_val hArr hK hK_odd hKs₁ (X := X) hs_pos hs ha_len
    change excessSum b' + 2 * b'.length ≤ (2 * w + 2 - a'.length) + H.edgeSet.ncard + matchingNum H at hvb
    have h2w : 2 * w + 2 - a'.length = w + z + 2 := by omega
    dsimp only [Y, d]; omega
  have hDz : D * a'.length + D * z = D * w := by rw [← Nat.mul_add]; congr 1; omega
  have hY_goal : Y ≤ D * z + D + save_D →
      D * a'.length + (excessSum b' + b'.length) - D - save_D ≤ D * w + H.edgeSet.ncard + bonus := fun hY => by omega
  apply hY_goal
  clear hsup hmc hmc1 hmc2 hK_bdry hK_odd_div hKs₁_odd hDz hY_goal
  by_cases hY0 : Y = 0
  · omega
  -- Regime 1: `D = 5` closes directly from `hY_I1` and `hd_le_2z`!
  by_cases hD5 : D = 5
  · subst hD5; have := hb7 (by omega); norm_num [T] at hY_I1; omega
  -- Regime 2: `13 ≤ D` closes via `gap2_k0_nonu_arith_ge13`!
  by_cases hD13 : 13 ≤ D
  · have hdom_D := shiftFam_k0_D_Cb_dom_bound (by omega) hax hbx hArr_x hbxD hdisj hcomp hbdry_le hbdry7 hbdry_deg
      hK hK_div hKs₁ hH_deg
    have hsave_dom : w - z ≤ domNumOn G K_star + gap2Q w bstar D + save_D := by
      change ax.length + countGe bx D - 1 ≤ W₁ + W₂ + X.card + domNumOn G K_star + gap2Q w (bdryDef G D K_star) D - 1 at hdom_D
      rw [hK_bstar] at hdom_D
      have hpos : 2 ≤ ax.length + countGe bx D := by have := isValidSeq_length_pos hax; omega
      omega
    obtain ⟨hd10, hd14⟩ := domNumOn_band_ge13 hD13 (hcomp K_star hK) hK_div hK_bstar hb hb7
    exact gap2_k0_nonu_arith_ge13 hD13 hw hb hz1 hd_le_2z hY_I1 hY_I2 hI3_0 hsave_dom hd10 hd14
  -- Regime 3: `6 ≤ D ≤ 12` closes via `gap2_k0_nonu_regime3`!
  have ha_len_eq : a.length = W₁ + (w - z) := by
    have : a'.length = a.length - W₁ := List.length_drop; omega
  have hYd_le : (Y + d) + (H.edgeSet.ncard + matchingNum H) ≤ excessSum b' + 2 * b'.length := by
    dsimp only [Y, d] at hY0 ⊢; omega
  have hb'_head' : D / 2 + 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card))[0]'hb'_pos := hhead
  exact gap2_k0_nonu_regime3 (by omega) (by omega) hw hb hb7 hz1 hz_lt hd_le_2z
    hax hbx hArr_x hax_drop hbx_drop hbxD hcD_le hdisj hcomp hbdry_le hbdry7 hbdry_deg
    hK hK_odd hK_bstar hKs₁ hH_deg ha_len_eq hb'_pos hb'_head' hYd_le (by omega)
    hY_I1 hY_I2 hI3_0

end Erdos561
