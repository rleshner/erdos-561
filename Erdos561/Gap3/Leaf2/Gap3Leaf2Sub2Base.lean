module

public import Erdos561.Gap3.Leaf2.Gap3Leaf2

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- **Unconditional `t ≤ Δ` Lemma**: If `a[0] = D`, `Δ(H) ≤ D - 1`, and `G → (a, b)`,
then `b.length ≤ K_star.card / 2 + X.card`. -/
theorem sub2_t_le_Delta {N D : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X : Finset (Fin N)}
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (haD : a[0]'(isValidSeq_length_pos ha) = D)
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    b.length ≤ K_star.card / 2 + X.card := by
  set H := deleteVertsEdges (delIntEdges G K_star) X
  have hHle : H ≤ G := fun _ _ h => h.1.1
  rcases hArr H hHle with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
  · exfalso
    let i0 : Fin a.length := ⟨0, isValidSeq_length_pos ha⟩
    have hsub : (Finset.univ : Finset (Fin a[i0])).image (fun l => cA ⟨i0, l.succ⟩) ⊆
        H.neighborFinset (cA ⟨i0, 0⟩) := fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      exact (mem_neighborFinset ..).mpr (cA.toHom.map_rel
        (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i0 l))
    have hinj : Function.Injective (fun l : Fin a[i0] => cA ⟨i0, l.succ⟩) := fun l₁ l₂ h =>
      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        H.card_neighborFinset_eq_degree] at hc
    have hdeg0 := hHdeg (cA ⟨i0, 0⟩)
    have hDpos : 1 ≤ D := by
      have := isValidSeq_pos ha i0; change 1 ≤ a[0]'(isValidSeq_length_pos ha) at this; omega
    change a[0]'(isValidSeq_length_pos ha) ≤ _ at hc; omega
  · have hcov : ∀ x y, (G \ H).Adj x y → (true = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨
        x ∈ X ∨ y ∈ X ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := fun x y ⟨hGxy, hnotH⟩ => by
      by_cases hK' : x ∈ K_star ∧ y ∈ K_star
      · exact Or.inl ⟨rfl, hK'⟩
      · by_cases hx : x ∈ X
        · exact Or.inr (Or.inl hx)
        · by_cases hy : y ∈ X
          · exact Or.inr (Or.inr (Or.inl hy))
          · exact absurd ⟨⟨hGxy, fun h => hK' ⟨h.1, h.2.1⟩⟩, hx, hy⟩ hnotH
    have hle := starForest_len_le_cover_matching (G₀ := G \ H) true hcov hb cB
    have hbot_nu : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
      apply Nat.eq_zero_of_le_zero
      obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
      have hMe : M = ⊥ := le_bot_iff.mp hMle
      subst hMe; simp at hMc; omega
    simp only [↓reduceIte, hbot_nu, add_zero] at hle
    exact hle

end Erdos561
