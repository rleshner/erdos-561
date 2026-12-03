module

public import Erdos561.Gap2.Core.Gap2Tools

public section
open SimpleGraph Finset
open scoped Classical

namespace Erdos561

/-- Deleting X and a dominating set in the union of the components hits all
vertices of full degree. Each component contributes only its domination number. -/
theorem gap3_tauK_top_dom {N D : ℕ} {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v, G.degree v ≤ D) {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    {X : Finset (Fin N)} (hH : ∀ v, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D-1) :
    tauK G (D-1) ≤ X.card + (Ks.map (domNumOn G)).sum := by
  let C := Ks.toFinset.biUnion id
  obtain ⟨Q,hQ,eqQ⟩ := exists_min_domSet G C
  let U := X ∪ Q
  have hcard : U.card ≤ X.card + (Ks.map (domNumOn G)).sum := by
    apply (Finset.card_union_le X Q).trans
    apply Nat.add_le_add_left
    rw [eqQ,← List.sum_toFinset _ hnd]
    exact domNumOn_biUnion_le G Ks.toFinset id
  apply le_trans (b := U.card) _ hcard
  apply tauAB_le_of_coloring
  apply (hasABColoring_zero_iff _ _).mpr
  intro v
  by_cases hv : v ∈ U
  · have hz : (deleteVertsEdges G U).neighborFinset v = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ((mem_neighborFinset _ _ _).mp hw).2.1 hv
    simpa only [← card_neighborFinset_eq_degree,hz,Finset.card_empty] using Nat.zero_le (D-1)
  by_cases hc : v ∈ C
  · obtain hvQ | ⟨u,hu,hadj⟩ := hQ.2 v hc
    · exact (hv (Finset.mem_union_right _ hvQ)).elim
    have hsub : (deleteVertsEdges G U).neighborFinset v ⊆ (G.neighborFinset v).erase u := by
      intro w hw
      have ha := (mem_neighborFinset _ _ _).mp hw
      refine Finset.mem_erase.mpr ⟨?_,(mem_neighborFinset _ _ _).mpr ha.1⟩
      rintro rfl
      exact ha.2.2 (Finset.mem_union_right _ hu)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hadj.symm),card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at hle
    exact hle.trans (Nat.sub_le_sub_right (hdeg v) 1)
  · have hsub : (deleteVertsEdges G U).neighborFinset v ⊆ (deleteVertsEdges (delIntEdgesList G Ks) X).neighborFinset v := by
      intro w hw
      have ha := (mem_neighborFinset _ _ _).mp hw
      exact (mem_neighborFinset _ _ _).mpr ⟨(delIntEdgesList_adj_iff G Ks v w).mpr
        ⟨ha.1,fun K hK hh => hc (Finset.mem_biUnion.mpr ⟨K,List.mem_toFinset.mpr hK,hh.1⟩)⟩,
        fun h => ha.2.1 (Finset.mem_union_left _ h), fun h => ha.2.2 (Finset.mem_union_left _ h)⟩
    have hle := Finset.card_le_card hsub
    simp only [card_neighborFinset_eq_degree] at hle
    exact hle.trans (hH v)

/-- Uniform top-star endpoint bound for both colours by symmetry. -/
theorem gap3_top_star_endpoint {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v, G.degree v ≤ D) {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    (hc : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} (hH : ∀ v, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D-1)
    {a b : List ℕ} (ha : IsValidSeq a) (hab : Arrows G (starForestL a) (starForestL b))
    (hb : 1 ≤ countGe b D) :
    a.length + countGe b D - 1 + Ks.length * ((D-2)/2) ≤ X.card + (Ks.map (fun K => K.card/2)).sum := by
  have he := tauK_ge_of_arrows_right (k := D-1) ha hab (by simpa only [show D-1+1 = D by omega] using hb)
  rw [show D-1+1 = D by omega] at he
  have hbound := he.trans (gap3_tauK_top_dom hdeg hnd hH)
  have hsum (L : List (Finset (Fin N))) (hL : ∀ K ∈ L, K ∈ Ks) :
      (L.map (domNumOn G)).sum + L.length * ((D-2)/2) ≤ (L.map (fun K => K.card/2)).sum := by
    induction L with
    | nil => simp
    | cons K L ih =>
      have hK := hc K (hL K (List.mem_cons_self ..))
      have hodd := oddDegDComp_card_eq hK
      have hge := hK.hge
      have hh := small_comp_domination hD G K (show K.card = 2*(K.card/2)+1 by omega) hge
        (fun v hv => (show degIn G K v ≤ G.degree v by
          unfold degIn
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_le_card fun u hu => (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hu).2).trans (hK.hdeg_G v hv).le)
        (show bdryDef G D K ≤ D-1 from hK.hb_le.trans (by omega))
      have hi := ih (fun J hJ => hL J (List.mem_cons_of_mem _ hJ))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have hs := hsum Ks (fun _ h => h)
  omega

end Erdos561
