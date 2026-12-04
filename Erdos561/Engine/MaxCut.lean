module

public import Erdos561.Engine.Domination
public import Erdos561.Core.LovaszBound

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma maxCut_side_degree {N : ℕ} (G : SimpleGraph (Fin N)) {K A : Finset (Fin N)}
    (hA : A ⊆ K)
    (maximal : ∀ B ⊆ K, (crossEdges G B (K \ B)).card ≤ (crossEdges G A (K \ A)).card)
    {v : Fin N} (hv : v ∈ A) : 2 * degIn G A v ≤ degIn G K v := by
  let B := K \ A
  have hvB : v ∉ B := fun h => (Finset.mem_sdiff.mp h).2 hv
  have hmove := maximal (A.erase v) ((Finset.erase_subset ..).trans hA)
  rw [Finset.sdiff_erase (hA hv)] at hmove
  change (crossEdges G (A.erase v) (insert v B)).card ≤ (crossEdges G A B).card at hmove
  have moved : (crossEdges G (A.erase v) (insert v B)).card =
      degIn G A v + (crossEdges G (A.erase v) B).card := by
    rw [← Finset.singleton_union, crossEdges_union_right G _ _ _ (by simpa using hvB),
      crossEdges_symm G (A.erase v) {v}, card_crossEdges_eq_sum G {v}, Finset.sum_singleton,
      Finset.filter_erase, Finset.erase_eq_of_notMem (show v ∉ A.filter (G.Adj v) from notMem_nbrIn_self G A v)]
    rfl
  have old : (crossEdges G A B).card = degIn G B v + (crossEdges G (A.erase v) B).card := by
    rw [card_crossEdges_eq_sum, card_crossEdges_eq_sum]
    exact (Finset.add_sum_erase _ _ hv).symm
  have split : degIn G A v + degIn G B v = degIn G K v := by
    unfold degIn
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff),
      ← Finset.filter_union, Finset.union_sdiff_of_subset hA]
  omega

/-- A maximum cut has at most half the internal neighbors on a vertex's own side.
Choose its smaller side as `A`. -/
theorem exists_maxCut_half_both {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) :
    ∃ A ⊆ K, A.card ≤ K.card / 2 ∧
      ∀ v ∈ K, 2 * degIn G (if v ∈ A then A else K \ A) v ≤ degIn G K v := by
  let score := fun A : Finset (Fin N) => (crossEdges G A (K \ A)).card
  have swap (A : Finset (Fin N)) (hA : A ⊆ K) : score (K \ A) = score A := by
    dsimp only [score]
    rw [Finset.sdiff_sdiff_eq_self hA, crossEdges_symm]
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image K.powerset score
    ⟨∅, Finset.empty_mem_powerset _⟩
  have hCK := Finset.mem_powerset.mp hC
  obtain ⟨A, hA, hcard, hs⟩ : ∃ A ⊆ K, A.card ≤ K.card / 2 ∧ score A = score C := by
    by_cases small : C.card ≤ K.card / 2
    · exact ⟨C, hCK, small, rfl⟩
    · exact ⟨K \ C, Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hCK]; omega, swap C hCK⟩
  have hmaxA (T : Finset (Fin N)) (hT : T ⊆ K) : score T ≤ score A :=
    hs ▸ hmax T (Finset.mem_powerset.mpr hT)
  refine ⟨A, hA, hcard, fun v hv => ?_⟩
  split_ifs with hvA
  · exact maxCut_side_degree G hA hmaxA hvA
  · exact maxCut_side_degree G Finset.sdiff_subset (fun T hT => (hmaxA T hT).trans_eq (swap A hA).symm)
      (Finset.mem_sdiff.mpr ⟨hv, hvA⟩)

end Erdos561
