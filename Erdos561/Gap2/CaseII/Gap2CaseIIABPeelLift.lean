module

public import Erdos561.Gap2.CaseII.Gap2CaseIIABPeelBase

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable section

/-- Base even-`M ≥ 6`, general `(α₀, β₀)` (`1 ≤ α₀, 1 ≤ β₀, α₀ + β₀ = M`) peel bound:
`(∑ h ∈ Icc 1 M, layerW F₀ h) + tauAB H₀ α₀ β₀ ≤ e(H₀) + (M / 2 + 2)`. -/
theorem peel_to_M_base_evenM_ab {N M α₀ β₀ L_bound : ℕ}
    (hM6 : 6 ≤ M) (hM_even : Even M) (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum : α₀ + β₀ = M)
    {H₀ : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, H₀.degree v ≤ M)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d₀ k : ℕ}
    {S₀ : Finset ℕ} (hS₀ : ∀ x ∈ S₀, x ≤ d₀)
    (hH₀ : ArrowsFam H₀ (shiftFam n m d₀ S₀ k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d₀ S₀ k) < L_bound) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) + tauAB H₀ α₀ β₀ ≤
      H₀.edgeSet.ncard + (M / 2 + 2) := by
  by_cases hcol : HasABColoring H₀ α₀ β₀
  · rw [tauAB_eq_zero_of_hasABColoring hcol, add_zero]
    exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) M)
      (le_trans (hIH le_rfl hn hm hS₀ hH₀ hLlt) (Nat.le_add_right _ _))
  have hcomp_ex : ∃ Ks : List (Finset (Fin N)),
      Ks.Nodup ∧ Ks.Pairwise Disjoint ∧
      (∀ K ∈ Ks, (inducedOn H₀ K).edgeSet.ncard = M * (K.card / 2) + (M - bdryDef H₀ M K) / 2) ∧
      M * (tauAB H₀ α₀ β₀ - 1) ≤ 2 * (Ks.map (fun K => (M - bdryDef H₀ M K) / 2)).sum := by
    by_cases hle : α₀ ≤ β₀
    · exact exists_ab_evenM_comps hM_even hα1 hle hsum hdeg hcol
    · rw [tauAB_swap]
      exact exists_ab_evenM_comps hM_even hβ1 (by omega) (by omega) hdeg
        (fun h => hcol (hasABColoring_swap h))
  obtain ⟨Ks, hnd, hdisj, hKedges0, htau_ub⟩ := hcomp_ex
  let eF : Finset (Fin N) → ℕ := fun K => (M - bdryDef H₀ M K) / 2
  obtain ⟨Ks', c, hperm, hmono, hc_sum, hc_pre⟩ :=
    sorted_component_peel hn hm hS₀ hH₀ hIH hLlt (le_refl M) hnd hdisj eF hKedges0
  have hpre' : ∀ m' ≤ Ks'.length,
      (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) +
        (∑ i ∈ Finset.range m',
          ((∑ j ∈ Finset.range (i + 1), c j) * ((Ks'.getD i ∅).card / 2) + eF (Ks'.getD i ∅))) ≤
      (∑ j ∈ Finset.range m', c j * (2 * ((Ks'.getD j ∅).card / 2) - 1)) + H₀.edgeSet.ncard := by
    intro m' hm'
    simpa only [Nat.sub_self, zero_add] using hc_pre m' hm'
  have habel := greedy_peel_abel_arith (by omega : 2 ≤ M)
    (fun i => (Ks'.getD i ∅).card / 2) (fun i => eF (Ks'.getD i ∅)) c hmono hc_sum hpre'
  have hsum_e : ∑ i ∈ Finset.range Ks'.length, eF (Ks'.getD i ∅) = (Ks.map eF).sum := by
    rw [sum_range_getD_eq_map_sum, (hperm.map eF).sum_eq]
  have htau' : M * (tauAB H₀ α₀ β₀ - 1) ≤ 2 * ∑ i ∈ Finset.range Ks'.length, eF (Ks'.getD i ∅) := by
    rw [hsum_e]; exact htau_ub
  have hcl := greedy_peel_alpha1_close (by omega : 3 ≤ M) (fun i => eF (Ks'.getD i ∅))
    (fun i _ => by dsimp only [eF]; omega) htau' habel
  have hif : (if M = 3 then 1 else M / 2 + 1) = M / 2 + 1 := by split_ifs <;> omega
  rw [hif] at hcl; omega

end

end Erdos561
