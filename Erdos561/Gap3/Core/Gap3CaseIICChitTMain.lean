module

public import Erdos561.Gap3.Core.Gap3CaseIICChitT

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Helper: If `M_H ≤ H_2`, then `M_H.edgeSet.ncard + (H_2 \ M_H).edgeSet.ncard = H_2.edgeSet.ncard`. -/
lemma edgeSet_ncard_add_sdiff {N : ℕ} {H_2 M_H : SimpleGraph (Fin N)} (hle : M_H ≤ H_2) :
    M_H.edgeSet.ncard + (H_2 \ M_H).edgeSet.ncard = H_2.edgeSet.ncard := by
  have hdisj : Disjoint M_H.edgeFinset (H_2 \ M_H).edgeFinset := by
    rw [Finset.disjoint_left]; intro e he1 he2
    induction e using Sym2.ind with
    | _ x y => exact ((H_2 \ M_H).mem_edgeFinset.mp he2).2 (M_H.mem_edgeFinset.mp he1)
  have hunion : M_H.edgeFinset ∪ (H_2 \ M_H).edgeFinset = H_2.edgeFinset := by
    ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro (hM | ⟨hH, _⟩); exact hle hM; exact hH
      · intro hH; by_cases hM : M_H.Adj x y; exact Or.inl hM; exact Or.inr ⟨hH, hM⟩
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hc
  rw [← M_H.coe_edgeFinset, ← (H_2 \ M_H).coe_edgeFinset, ← H_2.coe_edgeFinset,
      Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  omega

end Erdos561
