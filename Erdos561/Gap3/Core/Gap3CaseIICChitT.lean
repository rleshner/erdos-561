module

public import Erdos561.Gap3.Core.Gap3CaseITools

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Subadditivity of `tauK`: `tauK H 1 ≤ U.card + tauK (deleteVertsEdges H U) 1`. -/
lemma tauK_one_le_add_deleteVertsEdges {N : ℕ} (H : SimpleGraph (Fin N)) (U : Finset (Fin N)) :
    tauK H 1 ≤ U.card + tauK (deleteVertsEdges H U) 1 :=
  tauK_le_card_add_deleteVertsEdges H U 1

/-- For ANY valid family `F'` arrowed by `H`, `layerW F' 2 ≤ tauK H 1`!
(Because `h = 2` ONLY has `(2, 1)` and `(1, 2)` — zero Lovász needed!) -/
lemma layerW_two_le_tauK1 {N : ℕ} {H : SimpleGraph (Fin N)}
    {F' : Finset (List ℕ × List ℕ)} (hF'_val : IsValidFam F') (hArr : ArrowsFam H F') :
    layerW F' 2 ≤ tauK H 1 := by
  obtain ⟨a, b, sum, bound⟩ := exists_tauAB_ge_layerW hF'_val hArr (h:=2) le_rfl
  have splits : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
  rcases splits with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact bound
  · exact bound.trans_eq (tauAB_comm H 0 1)

end Erdos561
