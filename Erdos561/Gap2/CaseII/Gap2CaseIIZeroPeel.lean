module

public import Erdos561.Gap2.CaseII.Gap2CaseIIDegPeel

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Any `(α, β)` with `α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)` admits an `(α, β)`-coloring
whenever `Δ(G) ≤ α + β`. -/
lemma hasABColoring_zeroOffset {N α β : ℕ} {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ α + β)
    (hzo : α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) :
    HasABColoring G α β := by
  rcases hzo with rfl | rfl | ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  · exact hasABColoring_zero_left (fun v => by have := hdeg v; omega)
  · exact hasABColoring_zero_right (fun v => by have := hdeg v; omega)
  · have hcol := hasABColoring_even_even G p q (fun v => by have := hdeg v; omega)
    have hα : 2 * p = α := by omega
    have hβ : 2 * q = β := by omega
    rwa [hα, hβ] at hcol

/-- **Zero-Offset Max-Degree Inductive Peel (`degree_peel_sum_zeroOffset`)**:
For any `H` arrowing `F' = shiftFam n m d' S' k` with `targetLFam F' < L_bound` and
`IH_shift L_bound`, any `1 ≤ M ≤ D`, and any `αf βf : ℕ → ℕ` such that for every
`h ∈ Icc (M + 1) D`: `αf h + βf h = h - 1` and `(αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h)))`:
`(∑ h ∈ Icc 1 M, layerW F' h) + ∑ h ∈ Icc (M + 1) D, tauAB H (αf h) (βf h) ≤ H.edgeSet.ncard`. -/
theorem degree_peel_sum_zeroOffset {N D M L_bound : ℕ}
    (hM1 : 1 ≤ M) (_hMD : M ≤ D)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (αf βf : ℕ → ℕ)
    (hspec : ∀ h ∈ Finset.Icc (M + 1) D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h)))) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) +
      ∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h) ≤ H.edgeSet.ncard := by
  suffices hmain : ∀ e : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = e →
      ∀ (d₀ : ℕ) (S₀ : Finset ℕ), (∀ x ∈ S₀, x ≤ d₀) →
      ArrowsFam G (shiftFam n m d₀ S₀ k) →
      targetLFam (shiftFam n m d₀ S₀ k) < L_bound →
      (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) +
        ∑ h ∈ Finset.Icc (M + 1) D, tauAB G (αf h) (βf h) ≤ G.edgeSet.ncard by
    exact hmain H.edgeSet.ncard H rfl d' S' hS' hH hLlt
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro G he d₀ S₀ hS₀ hG hL
    set F₀ := shiftFam n m d₀ S₀ k
    by_cases hdegM : ∀ v : Fin N, G.degree v ≤ M
    · have htau0 : ∑ h ∈ Finset.Icc (M + 1) D, tauAB G (αf h) (βf h) = 0 := by
        refine Finset.sum_eq_zero (fun h hh => ?_)
        have hhM : M + 1 ≤ h := (Finset.mem_Icc.mp hh).1
        obtain ⟨hsum, hzo⟩ := hspec h hh
        exact tauAB_eq_zero_of_hasABColoring (hasABColoring_zeroOffset
          (fun v => by have := hdegM v; omega) hzo)
      rw [htau0, add_zero]
      have hF₀ := isValidFam_shiftFam hn hm d₀ S₀ k
      have heG : targetLFam F₀ ≤ G.edgeSet.ncard := hIH le_rfl hn hm hS₀ hG hL
      have hsum_le : ∑ h ∈ Finset.Icc 1 M, layerW F₀ h ≤ targetLFam F₀ := by
        rw [targetLFam_eq_sum_layerW hF₀]
        set A := (Finset.Icc 1 M).filter (fun h => h ≤ ellFam F₀ 2)
        have hEq : ∑ h ∈ Finset.Icc 1 M, layerW F₀ h = ∑ h ∈ A, layerW F₀ h := by
          rw [Finset.sum_subset (Finset.filter_subset ..)]
          intro h hh hnot
          have hgt : ellFam F₀ 2 < h := by
            by_contra hle; push Not at hle; exact hnot (Finset.mem_filter.mpr ⟨hh, hle⟩)
          exact layerW_eq_zero_of_ellFam_lt hF₀ hgt
        rw [hEq]
        exact Finset.sum_le_sum_of_subset (fun h hh => by
          rcases Finset.mem_filter.mp hh with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, h2⟩)
      exact le_trans hsum_le heG
    · push Not at hdegM
      obtain ⟨v₀, hv₀⟩ := hdegM
      have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨v₀, Finset.mem_univ v₀⟩
      obtain ⟨v, _, hv_max⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Fin N)) (fun u => G.degree u) huniv
      have hdv_ge : M + 1 ≤ G.degree v := lt_of_lt_of_le hv₀ (hv_max v₀ (Finset.mem_univ v₀))
      set G₁ := deleteVertexEdges G v
      have he_eq : G.edgeSet.ncard = G.degree v + G₁.edgeSet.ncard :=
        edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
      have he_lt : G₁.edgeSet.ncard < e := by omega
      have hG₁_eq : G₁ = deleteVertsEdges G {v} := by
        ext x y; simp [G₁, deleteVertexEdges, deleteVertsEdges]
      set S₁ := finsetAdd S₀ (Finset.range 2)
      have hS₁ : ∀ z ∈ S₁, z ≤ d₀ + 1 := finsetAdd_range_le hS₀
      have hG₁_arr : ArrowsFam G₁ (shiftFam n m (d₀ + 1) S₁ k) := by
        rw [hG₁_eq]
        have := arrowsFam_shiftFam_deleteVertsEdges hn hm hS₀ hG {v}
        simpa [Finset.card_singleton] using this
      have hL₁ : targetLFam (shiftFam n m (d₀ + 1) S₁ k) < L_bound :=
        lt_of_le_of_lt (targetLFam_shiftFam_full_shift_le hn hm hS₀ 1) hL
      have hih := ih G₁.edgeSet.ncard he_lt G₁ rfl (d₀ + 1) S₁ hS₁ hG₁_arr hL₁
      have hW_drop : ∑ h ∈ Finset.Icc 1 M, layerW F₀ h ≤
          M + ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m (d₀ + 1) S₁ k) h := by
        calc ∑ h ∈ Finset.Icc 1 M, layerW F₀ h
            ≤ ∑ h ∈ Finset.Icc 1 M, (1 + layerW (shiftFam n m (d₀ + 1) S₁ k) h) :=
              Finset.sum_le_sum (fun h hh => layerW_shiftFam_drop1_le hn hm hS₀ h (Finset.mem_Icc.mp hh).1)
          _ = (Finset.Icc 1 M).card + ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m (d₀ + 1) S₁ k) h := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          _ = M + ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m (d₀ + 1) S₁ k) h := by
              rw [Nat.card_Icc]; omega
      have htau_drop : ∑ h ∈ Finset.Icc (M + 1) D, tauAB G (αf h) (βf h) ≤
          (G.degree v - M) + ∑ h ∈ Finset.Icc (M + 1) D, tauAB G₁ (αf h) (βf h) := by
        have hper : ∀ h ∈ Finset.Icc (M + 1) D,
            tauAB G (αf h) (βf h) ≤
            (if h ≤ G.degree v then 1 else 0) + tauAB G₁ (αf h) (βf h) := by
          intro h hh
          by_cases hle : h ≤ G.degree v
          · simp only [hle, ↓reduceIte]
            have : tauAB G (αf h) (βf h) ≤ tauAB G₁ (αf h) (βf h) + 1 :=
              tauAB_le_deleteVertexEdges_succ G v (αf h) (βf h)
            omega
          · simp only [hle, ↓reduceIte, zero_add]
            obtain ⟨hsum, hzo⟩ := hspec h hh
            have h0 : tauAB G (αf h) (βf h) = 0 :=
              tauAB_eq_zero_of_hasABColoring (hasABColoring_zeroOffset
                (fun u => by have := hv_max u (Finset.mem_univ u); omega) hzo)
            omega
        calc ∑ h ∈ Finset.Icc (M + 1) D, tauAB G (αf h) (βf h)
            ≤ ∑ h ∈ Finset.Icc (M + 1) D, ((if h ≤ G.degree v then 1 else 0) +
                tauAB G₁ (αf h) (βf h)) := Finset.sum_le_sum hper
          _ = (∑ h ∈ Finset.Icc (M + 1) D, if h ≤ G.degree v then 1 else 0) +
              ∑ h ∈ Finset.Icc (M + 1) D, tauAB G₁ (αf h) (βf h) := Finset.sum_add_distrib
          _ ≤ (G.degree v - M) + ∑ h ∈ Finset.Icc (M + 1) D, tauAB G₁ (αf h) (βf h) := by
              gcongr
              rw [Finset.sum_boole, Nat.cast_id]
              have hsub : (Finset.Icc (M + 1) D).filter (fun h => h ≤ G.degree v) ⊆
                  Finset.Icc (M + 1) (G.degree v) := fun h hh => by
                rcases Finset.mem_filter.mp hh with ⟨h1, h2⟩
                exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, h2⟩
              have hc := Finset.card_le_card hsub
              rw [Nat.card_Icc] at hc; omega
      omega

/-- `countGe (dropSeqIter l c) u = countGe l (u + c)` for `1 ≤ u`. -/
lemma caseII_countGe_dropSeqIter (l : List ℕ) (c u : ℕ) (hu : 1 ≤ u) :
    countGe (dropSeqIter l c) u = countGe l (u + c) := by
  induction l with
  | nil => simp [dropSeqIter, countGe]
  | cons x xs ih =>
    unfold dropSeqIter countGe at ih ⊢
    simp only [List.filterMap_cons]
    by_cases hx : c + 1 ≤ x
    · simp only [hx, ↓reduceIte, List.filter_cons]
      by_cases hux : u + c ≤ x
      · have h1 : u ≤ x - c := by omega
        simp only [h1, hux, decide_true, ↓reduceIte, List.length_cons]
        exact congrArg (· + 1) ih
      · have h1 : ¬ (u ≤ x - c) := by omega
        simp only [h1, hux, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih
    · have hux : ¬ (u + c ≤ x) := by omega
      simp only [hx, hux, ↓reduceIte, List.filter_cons, decide_false, Bool.false_eq_true]
      exact ih

/-- Exact `k`-shift layer identity:
`layerW (shiftFam n m d S k) h = layerW (shiftFam n m d S 0) (h + k)` for every `1 ≤ h`. -/
lemma layerW_shiftFam_k_eq {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k : ℕ} {S : Finset ℕ} {h : ℕ} (hh : 1 ≤ h) :
    layerW (shiftFam n m d S k) h = layerW (shiftFam n m d S 0) (h + k) := by
  have hFk := isValidFam_shiftFam hn hm d S k
  have hF0 := isValidFam_shiftFam hn hm d S 0
  apply le_antisymm
  · by_cases hpos : layerW (shiftFam n m d S k) h = 0
    · omega
    have hne : (shiftFam n m d S k).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : layerW (shiftFam n m d S k) h = 0 := by rw [hemp]; unfold layerW; simp [lenFam]
      omega
    obtain ⟨⟨a, b⟩, hmem, hpmax⟩ := Finset.exists_mem_eq_sup (shiftFam n m d S k) hne
      (fun q => layerW ({q} : Finset (List ℕ × List ℕ)) h)
    have hWh : layerW (shiftFam n m d S k) h = layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h := by
      rw [layerW_eq_sup_singleton hFk h hh, hpmax]
    have hWh_pos : 1 ≤ layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h := by omega
    obtain ⟨u, v, hu1, hv1, huv, hAu, hBv, hWeq⟩ :=
      layerW_singleton_achieved (hFk _ hmem).1 (hFk _ hmem).2 (h := h) hh hWh_pos
    dsimp only at hAu hBv hWeq
    obtain ⟨_, x₀, hx₀S, c, hc, ha_eq, hb_eq⟩ := mem_shiftFam_iff.mp hmem
    dsimp only at ha_eq hb_eq
    have hAu' : countGe a u = countGe (n.drop x₀) (u + c) := by
      rw [ha_eq]
      exact caseII_countGe_dropSeqIter (n.drop x₀) c u hu1
    have hBv' : countGe b v = countGe (m.drop (d - x₀)) (v + (k - c)) := by
      rw [hb_eq]
      exact caseII_countGe_dropSeqIter (m.drop (d - x₀)) (k - c) v hv1
    have hna_ne : n.drop x₀ ≠ [] := by
      intro hnil
      have h0 : countGe (n.drop x₀) (u + c) = 0 := by rw [hnil]; simp [countGe]
      omega
    have hmb_ne : m.drop (d - x₀) ≠ [] := by
      intro hnil
      have h0 : countGe (m.drop (d - x₀)) (v + (k - c)) = 0 := by rw [hnil]; simp [countGe]
      omega
    have hmem0 : (n.drop x₀, m.drop (d - x₀)) ∈ shiftFam n m d S 0 := by
      rw [mem_shiftFam_iff]
      exact ⟨⟨hna_ne, hmb_ne⟩, x₀, hx₀S, 0, le_rfl,
        (dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))).symm,
        (dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))).symm⟩
    rw [hWh, hWeq, hAu', hBv', layerW_eq_sup_singleton hF0 (h + k) (by omega)]
    refine le_trans ?_ (Finset.le_sup (f := fun q => layerW ({q} : Finset (List ℕ × List ℕ)) (h + k)) hmem0)
    have hge := layerW_singleton_ge_of_countGe (hF0 _ hmem0).1 (hF0 _ hmem0).2
      (show 1 ≤ countGe (n.drop x₀) (u + c) by omega)
      (show 1 ≤ countGe (m.drop (d - x₀)) (v + (k - c)) by omega)
    have hsum : u + c + (v + (k - c)) - 1 = h + k := by omega
    rwa [hsum] at hge
  · by_cases hpos : layerW (shiftFam n m d S 0) (h + k) = 0
    · omega
    have hne : (shiftFam n m d S 0).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : layerW (shiftFam n m d S 0) (h + k) = 0 := by rw [hemp]; unfold layerW; simp [lenFam]
      omega
    obtain ⟨⟨a0, b0⟩, hmem0, hpmax⟩ := Finset.exists_mem_eq_sup (shiftFam n m d S 0) hne
      (fun q => layerW ({q} : Finset (List ℕ × List ℕ)) (h + k))
    have hWh : layerW (shiftFam n m d S 0) (h + k) =
        layerW ({(a0, b0)} : Finset (List ℕ × List ℕ)) (h + k) := by
      rw [layerW_eq_sup_singleton hF0 (h + k) (by omega), hpmax]
    have hWh_pos : 1 ≤ layerW ({(a0, b0)} : Finset (List ℕ × List ℕ)) (h + k) := by omega
    obtain ⟨u', v', hu'1, hv'1, huv', hAu', hBv', hWeq⟩ :=
      layerW_singleton_achieved (hF0 _ hmem0).1 (hF0 _ hmem0).2 (h := h + k) (by omega) hWh_pos
    dsimp only at hAu' hBv' hWeq
    obtain ⟨_, x₀, hx₀S, c0, hc0, ha0_eq, hb0_eq⟩ := mem_shiftFam_iff.mp hmem0
    dsimp only at ha0_eq hb0_eq
    have hc0_0 : c0 = 0 := by omega
    subst hc0_0
    rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at ha0_eq
    rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hb0_eq
    set c := min k (u' - 1)
    have hc_le : c ≤ k := Nat.min_le_left ..
    set u := u' - c
    set v := v' - (k - c)
    have hu1 : 1 ≤ u := by dsimp only [u, c]; omega
    have hv1 : 1 ≤ v := by dsimp only [v, c]; omega
    have huv : u + v - 1 = h := by dsimp only [u, v, c]; omega
    set a := dropSeqIter (n.drop x₀) c
    set b := dropSeqIter (m.drop (d - x₀)) (k - c)
    have hAu : countGe a u = countGe a0 u' := by
      rw [ha0_eq, caseII_countGe_dropSeqIter (n.drop x₀) c u hu1]; congr 1; dsimp only [u, c]; omega
    have hBv : countGe b v = countGe b0 v' := by
      rw [hb0_eq, caseII_countGe_dropSeqIter (m.drop (d - x₀)) (k - c) v hv1]; congr 1; dsimp only [v, c]; omega
    have ha_ne : a ≠ [] := by
      intro hnil; have h0 : countGe a u = 0 := by rw [hnil]; simp [countGe]
      omega
    have hb_ne : b ≠ [] := by
      intro hnil; have h0 : countGe b v = 0 := by rw [hnil]; simp [countGe]
      omega
    have hmem : (a, b) ∈ shiftFam n m d S k := by
      rw [mem_shiftFam_iff]
      exact ⟨⟨ha_ne, hb_ne⟩, x₀, hx₀S, c, hc_le, rfl, rfl⟩
    rw [hWh, hWeq, ← hAu, ← hBv, layerW_eq_sup_singleton hFk h hh]
    refine le_trans ?_ (Finset.le_sup (f := fun q => layerW ({q} : Finset (List ℕ × List ℕ)) h) hmem)
    have hge := layerW_singleton_ge_of_countGe (hFk _ hmem).1 (hFk _ hmem).2
      (show 1 ≤ countGe a u by omega) (show 1 ≤ countGe b v by omega)
    rwa [huv] at hge

end Erdos561
