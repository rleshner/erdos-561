module

public import Erdos561.Gap2.CaseII.Gap2CaseIIPeel

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 3. Inductive Max-Degree Peels (`degree_peel_sum_tau0` & `degree_peel_sum_tauAB`) -/

lemma layerW_shiftFam_drop1_le {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (h : ℕ) (hh : 1 ≤ h) :
    layerW (shiftFam n m d S k) h ≤
      1 + layerW (shiftFam n m (d + 1) (finsetAdd S (Finset.range 2)) k) h := by
  have hstep := step1Fam_shiftFam hn hm (k := k) hS
  have hF := isValidFam_shiftFam hn hm d S k
  set F := shiftFam n m d S k
  set F₁ := shiftFam n m (d + 1) (finsetAdd S (Finset.range 2)) k
  have hF₁_eq : F₁ = step1Fam F := by
    dsimp only [F₁, F]
    rw [hstep]
    congr 1
    ext z
    simp only [mem_finsetAdd_iff, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, w, hw, rfl⟩
      have : w = 0 ∨ w = 1 := by omega
      rcases this with rfl | rfl
      · left; simpa using hx
      · right; exact ⟨x, hx, rfl⟩
    · rintro (hz | ⟨x, hx, rfl⟩)
      · exact ⟨z, hz, 0, by omega, by omega⟩
      · exact ⟨x, hx, 1, by omega, rfl⟩
  -- Use `targetLFam_shiftFam_full_shift`? Even simpler: prove `layerW F h - 1 ≤ layerW (step1Fam F) h`
  -- directly from `ellFam (step1Fam F) r = ellFam F (r + 1)`!
  rw [hF₁_eq]
  unfold layerW
  by_cases hlen : lenFam F ≤ 1
  · have hle1 : ((Finset.Icc 2 (lenFam F + 1)).filter (fun j => h ≤ ellFam F j)).card ≤ 1 := by
      calc _ ≤ (Finset.Icc 2 (lenFam F + 1)).card := Finset.card_filter_le ..
        _ = lenFam F + 1 + 1 - 2 := Nat.card_Icc ..
        _ ≤ 1 := by omega
    omega
  · -- Map every `j ∈ Icc 3 (lenFam F + 1)` with `h ≤ ellFam F j` to `j - 1 ∈ Icc 2 (lenFam (step1Fam F) + 1)`!
    set A := (Finset.Icc 2 (lenFam F + 1)).filter (fun j => h ≤ ellFam F j)
    set B := (Finset.Icc 2 (lenFam (step1Fam F) + 1)).filter (fun j => h ≤ ellFam (step1Fam F) j)
    have hsub : (A.erase 2).image (fun j => j - 1) ⊆ B := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
      rcases Finset.mem_erase.mp hj with ⟨hj_ne, hjA⟩
      rcases Finset.mem_filter.mp hjA with ⟨hjI, hjell⟩
      have hj3 : 3 ≤ j := by have := (Finset.mem_Icc.mp hjI).1; omega
      have hell_r : h ≤ ellFam (step1Fam F) (j - 1) := by
        rw [ellFam_step1Fam hF (by omega : 2 ≤ j - 1)]
        have : j - 1 + 1 = j := by omega
        rw [this]; exact hjell
      have hr_le : j - 1 ≤ lenFam (step1Fam F) + 1 := by
        by_contra hgt; push Not at hgt
        have h0 := ellFam_eq_zero_of_gt (F := step1Fam F) hgt
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hr_le⟩, hell_r⟩
    have hinj : Set.InjOn (fun j : ℕ => j - 1) (A.erase 2 : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hj₁).2).1).1
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hj₂).2).1).1
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at hcard
    have herase : A.card ≤ 1 + (A.erase 2).card := by
      by_cases h2 : 2 ∈ A
      · rw [Finset.card_erase_of_mem h2]; omega
      · rw [Finset.erase_eq_of_notMem h2]; omega
    omega

/-- **General `(α_h, β_h)` Max-Degree Inductive Peel (`degree_peel_sum_tauAB`)**:
For any `H` arrowing `F' = shiftFam n m d' S' k` with `targetLFam F' < L_bound` and `IH_shift L_bound`,
any `1 ≤ M` with `M + 1 ≤ D`, and any `αf βf : ℕ → ℕ` with `∀ h ∈ Icc (M + 2) D, αf h + βf h = h - 1`:
`(∑ h ∈ Icc 1 M, W_h(F')) + ∑ h ∈ Icc (M + 2) D, tauAB H (αf h) (βf h) ≤ e(H)`! -/
theorem degree_peel_sum_tauAB {N D L_bound : ℕ} {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    {M : ℕ} (hM1 : 1 ≤ M) (_hMD : M + 1 ≤ D) (αf βf : ℕ → ℕ)
    (hsum : ∀ h ∈ Finset.Icc (M + 2) D, αf h + βf h = h - 1) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) +
      ∑ h ∈ Finset.Icc (M + 2) D, tauAB H (αf h) (βf h) ≤ H.edgeSet.ncard := by
  suffices hmain : ∀ e : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = e →
      ∀ (d₀ : ℕ) (S₀ : Finset ℕ), (∀ x ∈ S₀, x ≤ d₀) →
      ArrowsFam G (shiftFam n m d₀ S₀ k) →
      targetLFam (shiftFam n m d₀ S₀ k) < L_bound →
      (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) +
        ∑ h ∈ Finset.Icc (M + 2) D, tauAB G (αf h) (βf h) ≤ G.edgeSet.ncard by
    exact hmain H.edgeSet.ncard H rfl d' S' hS' hH hLlt
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro G he d₀ S₀ hS₀ hG hL
    set F₀ := shiftFam n m d₀ S₀ k
    by_cases hdegM : ∀ v : Fin N, G.degree v ≤ M
    · have htau0 : ∑ h ∈ Finset.Icc (M + 2) D, tauAB G (αf h) (βf h) = 0 := by
        refine Finset.sum_eq_zero (fun h hh => ?_)
        have hhM : M + 2 ≤ h := (Finset.mem_Icc.mp hh).1
        have hs := hsum h hh
        exact tauAB_eq_zero_of_hasABColoring (hasABColoring_of_deg_lt_add (fun v => by
          have := hdegM v; omega))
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
      obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N)) (fun u => G.degree u) huniv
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
      have htau_drop : ∑ h ∈ Finset.Icc (M + 2) D, tauAB G (αf h) (βf h) ≤
          (G.degree v - M) + ∑ h ∈ Finset.Icc (M + 2) D, tauAB G₁ (αf h) (βf h) := by
        have hper : ∀ h ∈ Finset.Icc (M + 2) D,
            tauAB G (αf h) (βf h) ≤
            (if h ≤ G.degree v + 1 then 1 else 0) + tauAB G₁ (αf h) (βf h) := by
          intro h hh
          by_cases hle : h ≤ G.degree v + 1
          · simp only [hle, ↓reduceIte]
            have : tauAB G (αf h) (βf h) ≤ tauAB G₁ (αf h) (βf h) + 1 :=
              tauAB_le_deleteVertexEdges_succ G v (αf h) (βf h); omega
          · simp only [hle, ↓reduceIte, zero_add]
            have hs := hsum h hh
            have h0 : tauAB G (αf h) (βf h) = 0 :=
              tauAB_eq_zero_of_hasABColoring (hasABColoring_of_deg_lt_add (fun u => by
                have := hv_max u (Finset.mem_univ u); omega))
            omega
        calc ∑ h ∈ Finset.Icc (M + 2) D, tauAB G (αf h) (βf h)
            ≤ ∑ h ∈ Finset.Icc (M + 2) D, ((if h ≤ G.degree v + 1 then 1 else 0) +
                tauAB G₁ (αf h) (βf h)) := Finset.sum_le_sum hper
          _ = (∑ h ∈ Finset.Icc (M + 2) D, if h ≤ G.degree v + 1 then 1 else 0) +
              ∑ h ∈ Finset.Icc (M + 2) D, tauAB G₁ (αf h) (βf h) := Finset.sum_add_distrib
          _ ≤ (G.degree v - M) + ∑ h ∈ Finset.Icc (M + 2) D, tauAB G₁ (αf h) (βf h) := by
              gcongr
              rw [Finset.sum_boole, Nat.cast_id]
              have hsub : (Finset.Icc (M + 2) D).filter (fun h => h ≤ G.degree v + 1) ⊆
                  Finset.Icc (M + 2) (G.degree v + 1) := fun h hh => by
                rcases Finset.mem_filter.mp hh with ⟨h1, h2⟩
                exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, h2⟩
              have hc := Finset.card_le_card hsub
              rw [Nat.card_Icc] at hc; omega
      omega


end Erdos561
