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

end Erdos561
