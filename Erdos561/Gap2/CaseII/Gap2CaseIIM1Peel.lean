module

public import Erdos561.Gap2.Core.Gap2Tools
public import Erdos561.Gap2.CaseII.Gap2CaseIIZeroPeel
public import Erdos561.Gap2.CaseII.Gap2CaseIIDeg2Nu

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma matchingNum_bot {N : ℕ} : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
  obtain ⟨M, hMle, _, hMcard⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
  have hsub : M.edgeSet ⊆ (⊥ : SimpleGraph (Fin N)).edgeSet := SimpleGraph.edgeSet_mono hMle
  have h0 : (⊥ : SimpleGraph (Fin N)).edgeSet = ∅ := by simp
  rw [h0, Set.subset_empty_iff] at hsub; rw [← hMcard, hsub, Set.ncard_empty]

/-- Pure matching-number Ramsey bound for `Δ(G) ≤ 2`: if every `R ≤ G` has
`p ≤ matchingNum R ∨ q ≤ matchingNum (G \ R)`, then `p + q - 1 ≤ matchingNum G + 1`. -/
lemma nu_arrows_le_nu_add_one {N : ℕ} (G : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hArr : ∀ R : SimpleGraph (Fin N), R ≤ G → p ≤ matchingNum R ∨ q ≤ matchingNum (G \ R)) :
    p + q - 1 ≤ matchingNum G + 1 := by
  have pos : p ≤ matchingNum G := (hArr G le_rfl).resolve_right (by
    rw [sdiff_self, matchingNum_bot]
    omega)
  obtain ⟨R, hR, red, split⟩ := deg_le_two_nu_split_succ G hdeg (p - 1)
  rw [Nat.min_eq_left (by omega : p - 1 ≤ matchingNum G)] at split
  have blue := (hArr R hR).resolve_left (by omega)
  omega

/-- For `Δ(G) ≤ 2` and `ArrowsFam G F₀`, `layerW F₀ 1 ≤ matchingNum G + 1`. -/
lemma layerW1_le_matchingNum_add_one {N : ℕ} {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) {F₀ : Finset (List ℕ × List ℕ)}
    (hF₀ : IsValidFam F₀) (hG : ArrowsFam G F₀) :
    layerW F₀ 1 ≤ matchingNum G + 1 := by
  by_cases h0 : layerW F₀ 1 = 0
  · omega
  have hne : F₀.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact h0 (by rw [hemp]; unfold layerW; simp [lenFam])
  obtain ⟨⟨a, b⟩, hmem, hpmax⟩ := Finset.exists_mem_eq_sup F₀ hne
    (fun q => layerW ({q} : Finset (List ℕ × List ℕ)) 1)
  have hWh : layerW F₀ 1 = layerW ({(a, b)} : Finset (List ℕ × List ℕ)) 1 := by
    rw [layerW_eq_sup_singleton hF₀ 1 le_rfl, hpmax]
  have hpos : 1 ≤ layerW ({(a, b)} : Finset (List ℕ × List ℕ)) 1 := by omega
  obtain ⟨U, V, hU1, hV1, hUV, _, _, hEq⟩ :=
    layerW_singleton_achieved (hF₀ _ hmem).1 (hF₀ _ hmem).2 le_rfl hpos
  have hU : U = 1 := by omega
  have hV : V = 1 := by omega
  subst hU; subst hV
  have ha := (hF₀ _ hmem).1; have hb := (hF₀ _ hmem).2
  change layerW ({(a, b)} : Finset (List ℕ × List ℕ)) 1 = countGe a 1 + countGe b 1 - 1 at hEq
  rw [ns_countGe_one_eq_length ha, ns_countGe_one_eq_length hb] at hEq
  have hle := nu_arrows_le_nu_add_one G hdeg (isValidSeq_length_pos ha) (isValidSeq_length_pos hb)
    (fun R hR => by
      rcases hG _ hmem R hR with ⟨⟨cR⟩⟩ | ⟨⟨cB⟩⟩
      · exact Or.inl (length_le_matchingNum_of_copy ha cR)
      · exact Or.inr (length_le_matchingNum_of_copy hb cB))
  omega

/-- `M = 1` + `tau_{1,1}` peeling bound skipping a single layer `s ∈ Icc 4 D`:
zero-offset on `Icc 4 (s - 1)`, arbitrary `αf h + βf h = h - 1` on `Icc (s + 1) D`. -/
theorem degree_peel_sum_M1_plus_tau11_skip {N D s α₂ β₂ : ℕ}
    (hs4 : 4 ≤ s) (_hsD : s ≤ D) (hsum2 : α₂ + β₂ = 1)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc 4 (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hhi : ∀ h ∈ Finset.Icc (s + 1) D, αf h + βf h = h - 1) :
    layerW (shiftFam n m d' S' k) 1 + tauAB H α₂ β₂ + tauAB H 1 1 +
      (∑ h ∈ Finset.Icc 4 (s - 1), tauAB H (αf h) (βf h)) +
      (∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard + 1 := by
  have bound := degree_peel_with_tail (M := 2) (q := 3) (slack := 1) hn hm
    {1} (by simp) [(α₂, β₂), (1, 1)] (by simp) (by decide) le_rfl (fun _ => hs4) αf βf hzo hhi
    (fun G d S deg _ arr _ => by
      have width := layerW1_le_matchingNum_add_one deg (isValidFam_shiftFam hn hm d S k) arr
      have hit := matchingNum_add_tau10_add_tau11_le_edges G
      have eq : tauAB G α₂ β₂ = tauAB G 1 0 := by
        rcases (show (α₂ = 1 ∧ β₂ = 0) ∨ (α₂ = 0 ∧ β₂ = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact tauAB_comm G 0 1
      simp only [Finset.sum_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, eq]
      omega) hS' hH (Nat.lt_succ_self _)
  simpa only [Finset.sum_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, Nat.add_assoc] using bound

/-- **`M = 1` + `tau_{1,1}` Degree Peel (`degree_peel_sum_M1_plus_tau11`)**:
For any `3 ≤ D`, `α₂ + β₂ = 1`, and zero-offset `(αf, βf)` on `Icc 4 D`:
`layerW F' 1 + tauAB H α₂ β₂ + tauAB H 1 1 + ∑_{4..D} tauAB H (αf h) (βf h) ≤ e(H) + 1`. -/
theorem degree_peel_sum_M1_plus_tau11 {N D α₂ β₂ : ℕ}
    (_hD3 : 3 ≤ D) (hsum2 : α₂ + β₂ = 1)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc 4 D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h)))) :
    layerW (shiftFam n m d' S' k) 1 + tauAB H α₂ β₂ + tauAB H 1 1 +
      (∑ h ∈ Finset.Icc 4 D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard + 1 := by
  have bound := degree_peel_sum_M1_plus_tau11_skip (D := D + 1) (s := D + 1) (by omega) le_rfl
    hsum2 hn hm hS' hH αf βf (by simpa using hzo) (by simp)
  simpa using bound

end Erdos561
