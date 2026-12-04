module

public import Erdos561.Gap2.CaseII.Gap2CaseIIABPeelBase

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable section

/-- Universal Odd-`M` `(Odd α, Even β)` component extraction companion to `exists_ab_evenM_comps`. -/
theorem exists_ab_oddM_comps {N M α β : ℕ} {G : SimpleGraph (Fin N)}
    (hM_odd : Odd M) (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (hβ_even : Even β) (hsum : α + β = M)
    (hdeg : ∀ v : Fin N, G.degree v ≤ M)
    (hnoCol : ¬ HasABColoring G α β) :
    ∃ Ks : List (Finset (Fin N)),
      Ks.Nodup ∧ Ks.Pairwise Disjoint ∧
      (∀ K ∈ Ks, (inducedOn G K).edgeSet.ncard = M * (K.card / 2) + (M - bdryDef G M K) / 2) ∧
      M * (tauAB G α β - 1) ≤ 2 * (Ks.map (fun K => (M - bdryDef G M K) / 2)).sum :=
  exists_ab_oriented_comps hα1 hβ1 hsum (Or.inl ⟨hM_odd, hβ_even⟩) hdeg hnoCol

/-- Universal ALL-`M` (`3 ≤ M`, Even or Odd, ANY `1 ≤ α₀, 1 ≤ β₀, α₀ + β₀ = M`) component extraction. -/
theorem exists_ab_allM_comps {N M α₀ β₀ : ℕ} {G : SimpleGraph (Fin N)}
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum : α₀ + β₀ = M)
    (hdeg : ∀ v : Fin N, G.degree v ≤ M)
    (hnoCol : ¬ HasABColoring G α₀ β₀) :
    ∃ Ks : List (Finset (Fin N)),
      Ks.Nodup ∧ Ks.Pairwise Disjoint ∧
      (∀ K ∈ Ks, (inducedOn G K).edgeSet.ncard = M * (K.card / 2) + (M - bdryDef G M K) / 2) ∧
      M * (tauAB G α₀ β₀ - 1) ≤ 2 * (Ks.map (fun K => (M - bdryDef G M K) / 2)).sum := by
  by_cases hMe : Even M
  · by_cases hle : α₀ ≤ β₀
    · exact exists_ab_evenM_comps hMe hα1 hle hsum hdeg hnoCol
    · rw [tauAB_swap]
      exact exists_ab_evenM_comps hMe hβ1 (by omega) (by omega) hdeg
        (fun h => hnoCol (hasABColoring_swap h))
  · have hMo : Odd M := Nat.not_even_iff_odd.mp hMe
    by_cases hβe : Even β₀
    · exact exists_ab_oddM_comps hMo hα1 hβ1 hβe hsum hdeg hnoCol
    · have hαe : Even α₀ := by
        have hβo : Odd β₀ := Nat.not_even_iff_odd.mp hβe
        rcases hMo with ⟨p, hp⟩; rcases hβo with ⟨q, hq⟩; exact ⟨p - q, by omega⟩
      rw [tauAB_swap]
      exact exists_ab_oddM_comps hMo hβ1 hα1 hαe (by omega) hdeg
        (fun h => hnoCol (hasABColoring_swap h))

end

end Erdos561
