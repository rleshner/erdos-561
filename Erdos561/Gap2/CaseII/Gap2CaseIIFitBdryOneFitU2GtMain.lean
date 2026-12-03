module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtB0

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Closure via `fitBdry_t_2y2_sum_y4_le` (`|T₄| * c` Large) -/

/-- Under `hnoRedFB`, if `1 ≤ countGe w.a' 2`, every non-ZO layer `h ∈ Icc 4 ctx.D` is
single-slice dominated, `layerW ctx.F 2 + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' 2 - 1)`,
and `2 * w.a'.length + countGe w.a' 2 ≤ w.w_star + 2 + T₄.card * (w.w_star + 1 - w.a'.length) + ctx.Bonus`,
then `ctx.Goal` holds. -/
lemma fitBdry_t_gt_w_B0_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hx2_pos : 1 ≤ countGe w.a' 2)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    (hf2_ss : layerW ctx.F 2 + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' 2 - 1))
    (hf3_le : layerW ctx.F 3 + w.w_star ≤ ctx.Δ + (countGe w.a' 2 + countGe w.b' 2 - 1))
    (h4_ss : ∀ h ∈ Finset.Icc 4 ctx.D, ¬ IsZOCovered ctx h →
      layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1))
    (hT4_big : 2 * w.a'.length + countGe w.a' 2 ≤
      w.w_star + 2 +
        ((Finset.Icc 4 ctx.D).filter (fun h => ¬ IsZOCovered ctx h)).card *
          (w.w_star + 1 - w.a'.length) + ctx.Bonus) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hk0 : ctx.k = 0 := htop.hk0
  have hKcard := w.hK_card
  have hs_le : w.a'.length ≤ w.w_star := by omega
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  let T₄ := (Finset.Icc 4 ctx.D).filter (fun h => ¬ IsZOCovered ctx h)
  have hT4_sub : T₄ ⊆ Finset.Icc 4 ctx.D := Finset.filter_subset ..
  obtain ⟨z, htau_z, hmaster⟩ := fitBdry_t_2y2_sum_y4_le w hx2_pos T₄ hT4_sub
  have hW1 := fitBdry_k0_W1_le w hk0
  set c := w.w_star + 1 - w.a'.length
  -- Bound `∑_{h ∈ T₄} layerW ctx.F h`:
  have hsum_T4 : (∑ h ∈ T₄, layerW ctx.F h) + T₄.card * c ≤
      T₄.card * ctx.Δ + ∑ h ∈ T₄, countGe w.b' h := by
    have hper : ∀ h ∈ T₄, layerW ctx.F h + c ≤ ctx.Δ + countGe w.b' h := fun h hh => by
      rcases Finset.mem_filter.mp hh with ⟨hhI, hnotZO⟩
      have hss := h4_ss h hhI hnotZO
      dsimp only [c]; omega
    calc (∑ h ∈ T₄, layerW ctx.F h) + T₄.card * c
        = ∑ h ∈ T₄, (layerW ctx.F h + c) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ h ∈ T₄, (ctx.Δ + countGe w.b' h) := Finset.sum_le_sum hper
      _ = T₄.card * ctx.Δ + ∑ h ∈ T₄, countGe w.b' h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  -- Bound `∑_{h ∈ Icc 4 D \ T₄} layerW ctx.F h`:
  have hsum_U4 : ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, layerW ctx.F h ≤
      (Finset.Icc 4 ctx.D \ T₄).card * ctx.Δ + ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, z h := by
    have hper : ∀ h ∈ Finset.Icc 4 ctx.D \ T₄, layerW ctx.F h ≤ ctx.Δ + z h := fun h hh => by
      rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotT⟩
      have hZO : IsZOCovered ctx h := by
        by_contra hnotZO
        exact hnotT (Finset.mem_filter.mpr ⟨hhI, hnotZO⟩)
      rcases hZO with ⟨α, β, hsum, hzo, hle⟩
      exact le_trans hle (Nat.add_le_add_left (htau_z h hhI α β hsum hzo) _)
    calc ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, (ctx.Δ + z h) := Finset.sum_le_sum hper
      _ = (Finset.Icc 4 ctx.D \ T₄).card * ctx.Δ + ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, z h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hsplit_4 : ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h =
      (∑ h ∈ T₄, layerW ctx.F h) + ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, layerW ctx.F h := by
    have := Finset.sum_sdiff (f := fun h => layerW ctx.F h) hT4_sub; omega
  have hcard_4 : T₄.card + (Finset.Icc 4 ctx.D \ T₄).card = ctx.D - 3 := by
    have := Finset.card_sdiff_add_card_eq_card hT4_sub; rw [Nat.card_Icc] at this; omega
  have hsplit_1 : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      layerW ctx.F 1 + layerW ctx.F 2 + layerW ctx.F 3 + ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h := by
    have h1 : Finset.Icc 1 ctx.D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 ctx.D))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    omega
  have hD_mul : ctx.Δ + ctx.Δ + ctx.Δ + T₄.card * ctx.Δ + (Finset.Icc 4 ctx.D \ T₄).card * ctx.Δ =
      ctx.D * ctx.Δ := by
    have : 3 + T₄.card + (Finset.Icc 4 ctx.D \ T₄).card = ctx.D := by omega
    calc ctx.Δ + ctx.Δ + ctx.Δ + T₄.card * ctx.Δ + (Finset.Icc 4 ctx.D \ T₄).card * ctx.Δ
        = (3 + T₄.card + (Finset.Icc 4 ctx.D \ T₄).card) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have hBonus : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have _ := hnoRedFB
  show (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  change 2 * w.a'.length + countGe w.a' 2 ≤ w.w_star + 2 + T₄.card * c + ctx.Bonus at hT4_big
  omega

/-! ### 2. Closure via `degree_peel_sum_M1_plus_tau11` (`y₂ > q₂`, `|T₄| * (c - E_a)` Small) -/

/-- Under `hnoRedFB`, if `gap2Q w.w_star w.b_star 2 < countGe w.b' 2`, `1 ≤ countGe w.a' 2`,
every non-ZO layer `h ∈ Icc 4 ctx.D` is single-slice dominated, `f 3 ≤ x₂ + y₂ - 1 - w*`,
and `T₄.card * (w* + 1 - s - E_a) + 1 ≤ S₂ + (w* - q₂) + ctx.Bonus` (where `S₂ = w* - q₂` if
`f 2 ≤ s + y₂ - 1 - w*` and `S₂ = 0` otherwise), then `ctx.Goal` holds. -/
lemma fitBdry_t_gt_w_y2_gt_q2_dp_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    (hy2_gt : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hx2_pos : 1 ≤ countGe w.a' 2)
    (hf3_le : layerW ctx.F 3 + w.w_star ≤ ctx.Δ + (countGe w.a' 2 + countGe w.b' 2 - 1))
    (h4_ss : ∀ h ∈ Finset.Icc 4 ctx.D, ¬ IsZOCovered ctx h →
      layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1))
    {S₂ : ℕ}
    (hW2_surp : layerW ctx.F 2 + S₂ ≤ ctx.Δ + tauAB ctx.H 0 1)
    (hT4_small : ((Finset.Icc 4 ctx.D).filter (fun h => ¬ IsZOCovered ctx h)).card *
        (w.w_star + 1 - w.a'.length - excessSum w.a') + 1 ≤
      S₂ + (w.w_star - gap2Q w.w_star w.b_star 2) + ctx.Bonus) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hs_le : w.a'.length ≤ w.w_star := by omega
  let T₄ := (Finset.Icc 4 ctx.D).filter (fun h => ¬ IsZOCovered ctx h)
  have hT4_sub : T₄ ⊆ Finset.Icc 4 ctx.D := Finset.filter_subset ..
  -- Surplus at `h = 3` from `caseII_lemma43_q_obstruction_symm` at `(2, 2)`:
  have hW3_surp : layerW ctx.F 3 + (w.w_star - gap2Q w.w_star w.b_star 2) ≤ ctx.Δ + tauAB ctx.H 1 1 := by
    have ha'_def : w.a.drop (∑ K ∈ w.Ks₁, K.card / 2) = w.a' := rfl
    have hb'_def : w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card) = w.b' := rfl
    have hl43 := caseII_lemma43_q_obstruction_symm w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X)
      w.hbstar_deg (by decide : 1 ≤ 2) (by decide : 2 ≤ 2)
      (by rw [ha'_def]; exact hx2_pos) (by rw [hb'_def]; exact hy2_gt)
    change countGe w.a' 2 + countGe w.b' 2 ≤ gap2Q w.w_star w.b_star 2 + 1 + tauAB ctx.H 1 1 at hl43
    have hq_le_w : gap2Q w.w_star w.b_star 2 ≤ w.w_star := by
      have hb_lt := fitBdry_bstar_lt_wstar htop w
      have hmul := gap2Q_mul_le w.w_star w.b_star 2; omega
    omega
  -- Choose `(αf h, βf h)` on `Icc 4 ctx.D`: `(0, h - 1)` for `h ∈ T₄`, ZO witness for `h ∉ T₄`.
  let αf : ℕ → ℕ := fun h =>
    if hZO : IsZOCovered ctx h then hZO.choose else 0
  let βf : ℕ → ℕ := fun h =>
    if hZO : IsZOCovered ctx h then hZO.choose_spec.choose else h - 1
  have hspec4 : ∀ h ∈ Finset.Icc 4 ctx.D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))) := by
    intro h hh
    by_cases hZO : IsZOCovered ctx h
    · simp only [αf, βf, dif_pos hZO]
      have hsp := hZO.choose_spec.choose_spec
      exact ⟨hsp.1, hsp.2.1⟩
    · simp only [αf, βf, dif_neg hZO]
      exact ⟨by omega, Or.inl trivial⟩
  have hdp := degree_peel_sum_M1_plus_tau11 (D := ctx.D) (α₂ := 0) (β₂ := 1)
    (Nat.le_trans (by decide : 3 ≤ 5) hD5) rfl ctx.hn ctx.hm ctx.hS' ctx.hH_arr αf βf hspec4
  change layerW ctx.F' 1 + tauAB ctx.H 0 1 + tauAB ctx.H 1 1 +
    ∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h) ≤ ctx.H.edgeSet.ncard + 1 at hdp
  set d₄ := w.w_star + 1 - w.a'.length - excessSum w.a'
  have hsum_4 : ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h ≤
      (ctx.D - 3) * ctx.Δ + (∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h)) + T₄.card * d₄ := by
    have hper : ∀ h ∈ Finset.Icc 4 ctx.D,
        layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (αf h) (βf h) + if h ∈ T₄ then d₄ else 0 := by
      intro h hh
      by_cases hZO : IsZOCovered ctx h
      · have hnotT : h ∉ T₄ := fun hm => (Finset.mem_filter.mp hm).2 hZO
        simp only [αf, βf, dif_pos hZO, if_neg hnotT, add_zero]
        exact hZO.choose_spec.choose_spec.2.2
      · have hinT : h ∈ T₄ := Finset.mem_filter.mpr ⟨hh, hZO⟩
        simp only [αf, βf, dif_neg hZO, if_pos hinT]
        have hss := h4_ss h hh hZO
        have hU := fitBdry_U_bound w hfitA (by have := (Finset.mem_Icc.mp hh).1; omega : 2 ≤ h)
        dsimp only [d₄]; omega
    calc ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 4 ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h) + if h ∈ T₄ then d₄ else 0) :=
          Finset.sum_le_sum hper
      _ = (∑ _ ∈ Finset.Icc 4 ctx.D, ctx.Δ) + (∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h)) +
          ∑ h ∈ Finset.Icc 4 ctx.D, (if h ∈ T₄ then d₄ else 0) := by
          simp only [Finset.sum_add_distrib]
      _ = (ctx.D - 3) * ctx.Δ + (∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h)) + T₄.card * d₄ := by
          rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc,
            Finset.sum_ite, Finset.sum_const, smul_eq_mul, Finset.sum_const_zero, add_zero]
          have h1 : ctx.D + 1 - 4 = ctx.D - 3 := by omega
          have h2 : (Finset.Icc 4 ctx.D).filter (· ∈ T₄) = T₄ := by
            ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx => hT4_sub hx
          rw [h1, h2]
  have hW1_u : layerW ctx.F 1 ≤ ctx.Δ + layerW ctx.F' 1 := ctx.h1_untrapped
  have hsplit_1 : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      layerW ctx.F 1 + layerW ctx.F 2 + layerW ctx.F 3 + ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h := by
    have h1 : Finset.Icc 1 ctx.D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 ctx.D))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    omega
  have hD_mul : ctx.Δ + ctx.Δ + ctx.Δ + (ctx.D - 3) * ctx.Δ = ctx.D * ctx.Δ := by
    have : 3 + (ctx.D - 3) = ctx.D := by omega
    calc ctx.Δ + ctx.Δ + ctx.Δ + (ctx.D - 3) * ctx.Δ = (3 + (ctx.D - 3)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have hBonus : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have _ := hnoRedFB
  show (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  change T₄.card * d₄ + 1 ≤ S₂ + (w.w_star - gap2Q w.w_star w.b_star 2) + ctx.Bonus at hT4_small
  omega

end Erdos561
