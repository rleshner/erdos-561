module

public import Erdos561.Gap2.CaseII.Gap2CaseIINoTrig

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- **Joint `(b_R, b_B)` Smart-`U_K` Obstruction (`lemma43_smart_bRB`)**:
For a single minimum `(u - 1, v - 1)`-coloring `(U, R₀, B₀)` of `H`, `b_R + b_B ≤ b_star`
and the smart-`U_K` packing obstruction holds simultaneously on Red (budget `b_R`) and on
Blue (budget `b_B`), with NO `u = v` restriction! -/
theorem lemma43_smart_bRB {N u v : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {b_star : ℕ}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ b_star)
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    ∃ b_R b_B : ℕ, b_R + b_B ≤ b_star ∧
      (∀ t : ℕ, 2 ≤ u → t ≤ K_star.card →
        starPackCapGe a' u (K_star.card - t + (b_R - t)) < countGe a' u →
        t < countGe b' v →
        countGe a' u + countGe b' v ≤
          starPackCapGe a' u (K_star.card - t + (b_R - t)) + t + 1 + tauAB H (u - 1) (v - 1)) ∧
      (∀ t : ℕ, 2 ≤ v → t ≤ K_star.card →
        starPackCapGe b' v (K_star.card - t + (b_B - t)) < countGe b' v →
        t < countGe a' u →
        countGe a' u + countGe b' v ≤
          starPackCapGe b' v (K_star.card - t + (b_B - t)) + t + 1 + tauAB H (u - 1) (v - 1)) := by
  intro W₁ W₂ a' b' H
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB H (u - 1) (v - 1)
  rcases hUcol with ⟨R₀, hR₀le, hR₀deg, hB₀deg⟩
  set B₀ := deleteVertsEdges H U \ R₀
  set b_R := ∑ x ∈ K_star, R₀.degree x
  set b_B := ∑ x ∈ K_star, B₀.degree x
  have hbRB : b_R + b_B ≤ b_star :=
    (coloring_degree_sum_le hR₀le ((deleteVertsEdges_le ..).trans (deleteVertsEdges_le ..)) K_star).trans hbstar
  refine ⟨b_R, b_B, hbRB, ?_, ?_⟩
  · intro t hu2 ht_le hgt_a hgt_b
    rw [← hUcard]
    exact split_pack_of_coloring ha hb hArr hK hKs₁ hR₀deg hB₀deg le_rfl hu2 hv1 ht_le hgt_a hgt_b
  · intro t hv2 ht_le hgt_b hgt_a
    have hXb : X.card < b.length := by
      have hpos : 0 < countGe b' v := lt_of_le_of_lt (Nat.zero_le _) hgt_b
      have hle : countGe b' v ≤ b'.length := by unfold countGe; exact List.length_filter_le ..
      dsimp only [b'] at hle hpos; rw [List.length_drop] at hle; omega
    set G₁ := deleteVertsEdges G X
    set b₁ := b.drop X.card
    have hb₁_val : IsValidSeq b₁ := isValidSeq_drop hb X.card hXb
    have hArr1 : Arrows G₁ (starForestL b₁) (starForestL a) :=
      arrows_symm (arrows_deleteVertsEdges_right ha hb hArr X hXb)
    set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
    have hKs₂_compl : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
    have hb₁_drop : b₁.drop (∑ K ∈ Ks₂, K.card / 2) = b' := by
      dsimp only [b₁, b', W₂, Ks₂]; rw [List.drop_drop, add_comm]
    have hH_eq : deleteVertsEdges (delIntEdgesList G₁ Ks) ∅ = H := by
      ext x y; simp only [H, G₁, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.notMem_empty,
        not_false_eq_true, and_true]; tauto
    have hdiff_eq : deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U \ B₀ = R₀ := by
      rw [hH_eq]; ext x y; simp only [B₀, sdiff_adj]
      exact ⟨fun ⟨h1, h2⟩ => by by_contra h'; exact h2 ⟨h1, h'⟩, fun h => ⟨hR₀le h, fun h' => h'.2 h⟩⟩
    have hB₀deg' : ∀ x : Fin N, B₀.degree x ≤ v - 1 := fun x => by convert hB₀deg x
    have hR₀deg' : ∀ x : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U \ B₀).degree x ≤ u - 1 := fun x => by
      have : (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U \ B₀).degree x = R₀.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext w; simp only [mem_neighborFinset, hdiff_eq]
      rw [this]; exact hR₀deg x
    have hcore := split_pack_of_coloring hb₁_val ha hArr1 hK hKs₂_sub (R₀ := B₀) (X := ∅) (U := U)
      (fun x => by convert hB₀deg' x) (fun x => by convert hR₀deg' x)
      le_rfl hv2 hu1 ht_le (by rw [hb₁_drop]; convert hgt_b)
      (by simp only [hKs₂_compl, Finset.card_empty, add_zero]; exact hgt_a)
    dsimp only at hcore
    simp only [hKs₂_compl, Finset.card_empty, add_zero, hb₁_drop] at hcore
    have hcore' : countGe b' v + countGe a' u ≤
        starPackCapGe b' v (K_star.card - t + (b_B - t)) + t + 1 + U.card := by
      convert hcore
    rw [← hUcard]; omega

end Erdos561
