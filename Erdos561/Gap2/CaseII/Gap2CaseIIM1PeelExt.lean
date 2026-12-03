module

public import Erdos561.Gap2.CaseII.Gap2CaseIIM1Peel

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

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
  suffices hmain : ∀ e : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = e →
      ∀ (d₀ : ℕ) (S₀ : Finset ℕ), (∀ x ∈ S₀, x ≤ d₀) →
      ArrowsFam G (shiftFam n m d₀ S₀ k) →
      layerW (shiftFam n m d₀ S₀ k) 1 + tauAB G α₂ β₂ + tauAB G 1 1 +
        (∑ h ∈ Finset.Icc 4 (s - 1), tauAB G (αf h) (βf h)) +
        (∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h)) ≤ G.edgeSet.ncard + 1 by
    exact hmain H.edgeSet.ncard H rfl d' S' hS' hH
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro G he d₀ S₀ hS₀ hG
    by_cases hdeg_le : ∀ v : Fin N, G.degree v ≤ s - 1
    · have hhi0 : ∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h) = 0 :=
        Finset.sum_eq_zero (fun h hh => by
          have hsum := hhi h hh; have := (Finset.mem_Icc.mp hh).1
          exact tauAB_eq_zero_of_hasABColoring
            (hasABColoring_of_deg_lt_add (fun v => by have := hdeg_le v; omega)))
      rw [hhi0, add_zero]
      by_cases hs4eq : s = 4
      · subst hs4eq
        have hemp : Finset.Icc 4 3 = ∅ := by decide
        rw [hemp, Finset.sum_empty, add_zero]
        have hpeel := degree_peel_sum_M1_plus_tau11 (D := 3) le_rfl hsum2 hn hm hS₀ hG
          (fun _ => 0) (fun h => h - 1) (fun h hh => by simp at hh)
        have hemp' : Finset.Icc 4 3 = ∅ := by decide
        rw [hemp', Finset.sum_empty, add_zero] at hpeel; exact hpeel
      · exact degree_peel_sum_M1_plus_tau11 (D := s - 1) (by omega) hsum2 hn hm hS₀ hG αf βf hzo
    · push Not at hdeg_le
      obtain ⟨v₀, hv₀⟩ := hdeg_le
      obtain ⟨v, _, hv_max⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Fin N)) (fun u => G.degree u) ⟨v₀, Finset.mem_univ v₀⟩
      have hdv_ge : s ≤ G.degree v := by
        have := lt_of_lt_of_le hv₀ (hv_max v₀ (Finset.mem_univ v₀)); omega
      set G₁ := deleteVertexEdges G v
      have he_eq : G.edgeSet.ncard = G.degree v + G₁.edgeSet.ncard :=
        edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
      have hG₁_eq : G₁ = deleteVertsEdges G {v} := by
        ext x y; simp [G₁, deleteVertexEdges, deleteVertsEdges]
      set S₁ := finsetAdd S₀ (Finset.range 2)
      have hS₁ : ∀ z ∈ S₁, z ≤ d₀ + 1 := finsetAdd_range_le hS₀
      have hG₁_arr : ArrowsFam G₁ (shiftFam n m (d₀ + 1) S₁ k) := by
        rw [hG₁_eq]; simpa [Finset.card_singleton] using arrowsFam_shiftFam_deleteVertsEdges hn hm hS₀ hG {v}
      have hih := ih G₁.edgeSet.ncard (by omega) G₁ rfl (d₀ + 1) S₁ hS₁ hG₁_arr
      have hW_drop : layerW (shiftFam n m d₀ S₀ k) 1 ≤ 1 + layerW (shiftFam n m (d₀ + 1) S₁ k) 1 :=
        layerW_shiftFam_drop1_le (k := k) hn hm hS₀ 1 le_rfl
      have htau2_drop : tauAB G α₂ β₂ ≤ 1 + tauAB G₁ α₂ β₂ := by
        have := tauAB_le_deleteVertexEdges_succ G v α₂ β₂; change tauAB G α₂ β₂ ≤ tauAB G₁ α₂ β₂ + 1 at this; omega
      have htau3_drop : tauAB G 1 1 ≤ 1 + tauAB G₁ 1 1 := by
        have := tauAB_le_deleteVertexEdges_succ G v 1 1; change tauAB G 1 1 ≤ tauAB G₁ 1 1 + 1 at this; omega
      have htau4_drop : ∑ h ∈ Finset.Icc 4 (s - 1), tauAB G (αf h) (βf h) ≤
          (s - 4) + ∑ h ∈ Finset.Icc 4 (s - 1), tauAB G₁ (αf h) (βf h) := by
        calc ∑ h ∈ Finset.Icc 4 (s - 1), tauAB G (αf h) (βf h)
            ≤ ∑ h ∈ Finset.Icc 4 (s - 1), (1 + tauAB G₁ (αf h) (βf h)) :=
              Finset.sum_le_sum (fun h _ => by
                have := tauAB_le_deleteVertexEdges_succ G v (αf h) (βf h)
                change tauAB G (αf h) (βf h) ≤ tauAB G₁ (αf h) (βf h) + 1 at this; omega)
          _ = (Finset.Icc 4 (s - 1)).card + ∑ h ∈ Finset.Icc 4 (s - 1), tauAB G₁ (αf h) (βf h) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ (s - 4) + ∑ h ∈ Finset.Icc 4 (s - 1), tauAB G₁ (αf h) (βf h) := by
              rw [Nat.card_Icc]; omega
      have htauhi_drop : ∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h) ≤
          (G.degree v + 1 - s) + ∑ h ∈ Finset.Icc (s + 1) D, tauAB G₁ (αf h) (βf h) := by
        have hper : ∀ h ∈ Finset.Icc (s + 1) D,
            tauAB G (αf h) (βf h) ≤ (if h ≤ G.degree v + 1 then 1 else 0) + tauAB G₁ (αf h) (βf h) := fun h hh => by
          by_cases hle : h ≤ G.degree v + 1
          · simp only [hle, ↓reduceIte]
            have := tauAB_le_deleteVertexEdges_succ G v (αf h) (βf h)
            change tauAB G (αf h) (βf h) ≤ tauAB G₁ (αf h) (βf h) + 1 at this; omega
          · simp only [hle, ↓reduceIte, zero_add]
            have hsum := hhi h hh
            have h0 : tauAB G (αf h) (βf h) = 0 := tauAB_eq_zero_of_hasABColoring
              (hasABColoring_of_deg_lt_add (fun u => by have := hv_max u (Finset.mem_univ u); omega))
            omega
        calc ∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h)
            ≤ (∑ h ∈ Finset.Icc (s + 1) D, if h ≤ G.degree v + 1 then 1 else 0) +
                ∑ h ∈ Finset.Icc (s + 1) D, tauAB G₁ (αf h) (βf h) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper
          _ ≤ (G.degree v + 1 - s) + ∑ h ∈ Finset.Icc (s + 1) D, tauAB G₁ (αf h) (βf h) := by
              gcongr
              rw [Finset.sum_boole, Nat.cast_id]
              have hsub : (Finset.Icc (s + 1) D).filter (fun h => h ≤ G.degree v + 1) ⊆
                  Finset.Icc (s + 1) (G.degree v + 1) := fun h hh => by
                rcases Finset.mem_filter.mp hh with ⟨h1, h2⟩
                exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, h2⟩
              have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
      omega

end Erdos561
