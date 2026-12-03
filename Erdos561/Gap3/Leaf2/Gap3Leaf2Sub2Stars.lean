module

public import Erdos561.Engine.VDTutteBergeCore

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

lemma sub2_arrows_sdiff_matching {N : ℕ} {G M : SimpleGraph (Fin N)}
    (hMdeg : ∀ v : Fin N, M.degree v ≤ 1)
    {a b : List ℕ} (hb_len : 0 < b.length) (hb0 : 2 ≤ b[0])
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    (starForestL a).IsContained (G \ M) := by
  rcases hArr (G \ M) sdiff_le with hR | ⟨⟨cB⟩⟩
  · exact hR
  · exfalso
    let f : Fin b[(⟨0, hb_len⟩ : Fin b.length)] → Fin N := fun l => cB ⟨⟨0, hb_len⟩, l.succ⟩
    have hf_inj : Function.Injective f := fun l₁ l₂ hEq =>
      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective hEq)).2)
    have hsub : (Finset.univ : Finset (Fin b[(⟨0, hb_len⟩ : Fin b.length)])).image f ⊆
        M.neighborFinset (cB ⟨⟨0, hb_len⟩, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      rw [mem_neighborFinset]
      have hB := cB.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) ⟨0, hb_len⟩ l)
      by_contra hnotM; exact hB.2 ⟨hB.1, hnotM⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin,
      M.card_neighborFinset_eq_degree] at hcard
    have hb0' : 2 ≤ b[(⟨0, hb_len⟩ : Fin b.length)] := hb0
    have := hMdeg (cB ⟨⟨0, hb_len⟩, 0⟩); omega


end Erdos561
